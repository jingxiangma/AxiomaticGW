"""Use the real draft corpus to test source integrity and serial execution guards."""
import fcntl
import lzma
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import blowup_source_bundle as bundle
import replay_blowup_bundle as runner

CORPUS = bundle.INVENTORY.parent / "drafts-v1"


class Bundles(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.archive = CORPUS / "bl2-triple.jsonl.xz"
        self.pins = bundle.decode(bundle.INVENTORY.read_bytes())
        self.pin = self.pins["bl2-triple"]
        self.output = self.base / "output"

    def test_no_receipt_or_object_import(self):
        folder = self.base / "input"
        plan = bundle.extract(self.archive, folder, self.pin)
        for name in ("evidence.json", "Proof.olean", "proof.receipt.json"):
            (folder / name).write_text("stale")
        archive = self.base / "roundtrip.jsonl.xz"
        bundle.pack(folder, archive, self.pin)
        self.assertEqual(bundle.extract(archive, self.output, self.pin), plan)
        outputs = [p for p in self.output.rglob("*") if p.is_file()]
        self.assertEqual(len(outputs), len(plan["steps"]) + 1)
        for path in outputs:
            self.assertEqual(path.read_bytes(), (folder / path.relative_to(self.output)).read_bytes())
        with self.assertRaises(FileExistsError):
            bundle.extract(archive, self.output, self.pin)

    def test_same_index_different_surfaces(self):
        for tag, ids, size in (("bl2-triple", {0, 5, 6, 10, 11}, 20), ("f1-other", {0, 3}, 102)):
            archive = CORPUS / (tag + ".jsonl.xz")
            plan = bundle.extract(archive, self.base / tag, self.pins[tag], [0])
            self.assertEqual(set(map(int, plan["rows"])), ids)
            self.assertEqual(len(plan["steps"]), size)
            for indices in ([0, 0], [4]):
                with self.assertRaises(ValueError):
                    bundle.select(plan, indices)

    def test_triple_pairs_are_a_subset(self):
        def read(name):
            with lzma.open(CORPUS / (name + ".jsonl.xz"), "rb") as stream:
                pin = self.pins[name]
                bundle.check_library(bundle.decode(stream.readline()), pin)
                raw = bundle.canonical(bundle.decode(stream.readline()))
                return bundle.check_plan(raw, pin)
        tag = "bl2-triple-pairs"
        subset = read(tag)
        full = read(self.pins[tag]["subset_of"])
        self.assertEqual(subset["rows"], {i: r for i, r in full["rows"].items()
                                          if r["query"]["class"] == [0, 0, 3]})
        self.assertEqual(len(bundle.select(subset, [7])["steps"]), 510)
        self.assertEqual(len(bundle.select(full, [7])["steps"]), 4525)

    def test_changed_dependency(self):
        (self.base / "AxiomaticGW").symlink_to(bundle.ROOT / "AxiomaticGW", target_is_directory=True)
        (self.base / "lake-manifest.json").write_bytes((bundle.ROOT / "lake-manifest.json").read_bytes())
        (self.base / "lean-toolchain").write_text("changed")
        with self.assertRaisesRegex(ValueError, "checkout"):
            bundle.extract(self.archive, self.output, self.pin, repo=self.base)
        self.assertFalse(self.output.exists())

    def test_changed_source_outside_selected_closure(self):
        raw = lzma.decompress(self.archive.read_bytes())
        archive = self.base / "changed.jsonl.xz"
        self.assertIn(b"theorem source51At4 :", raw)
        archive.write_bytes(lzma.compress(raw.replace(b"theorem source51At4 :", b"theorem altered :")))
        with self.assertRaisesRegex(ValueError, "Changed proof"):
            bundle.extract(archive, self.output, self.pin, [0])
        self.assertFalse((self.output / "plan.json").exists())

    def test_wrong_plan_or_trailing_data(self):
        with self.assertRaisesRegex(ValueError, "Wrong proof plan"):
            bundle.extract(self.archive, self.output, dict(self.pin, plan=""))
        archive = self.base / "extended.jsonl.xz"
        archive.write_bytes(self.archive.read_bytes() + lzma.compress(b"extra"))
        with self.assertRaisesRegex(ValueError, "trailing"):
            bundle.extract(archive, self.output, self.pin)
        self.assertFalse((self.output / "plan.json").exists())

    def test_exclusive_replay(self):
        lock = self.base / "lock"
        with lock.open("a") as held, patch.object(runner, "replay_lean") as lean:
            fcntl.flock(held, fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                runner.replay(self.archive, self.output, self.pin, [], lock)
            lean.assert_not_called()
            self.assertFalse(self.output.exists())


if __name__ == "__main__":
    unittest.main()
