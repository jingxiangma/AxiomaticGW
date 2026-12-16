"""Check labelled class transport. Set GKM_PRODUCER and use Sage Python for live tests."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import gkm_stable_locus_class as exchange
from gkm_stable_locus_factors import check_factors


EXAMPLES = exchange.ROOT / "environments/gkm-stable-rational-loci"


def request_for(name):
    return json.loads((EXAMPLES / (name + "-request.json")).read_bytes())


class LocusExchange(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frame = json.loads(exchange.FRAME.read_bytes())

    def test_request_binding(self):
        request = request_for("chain")
        self.assertEqual(exchange.validate_request(request, self.frame)[1]["target"], "X2")
        for path, value in [
                (("vertices", 1, "marks"), [1, 5]), (("class", 0), 1), (("genus",), 1),
                (("vertices", 1, "genus"), 1), (("edges", 0, 2), True),
                (("vertices", 0, "image"), 4), (("insertions", 0, 0), "E3")]:
            case = copy.deepcopy(request)
            parent = case
            for key in path[:-1]:
                parent = parent[key]
            parent[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                exchange.validate_request(case, self.frame)

    def test_native_amplitude_uses_the_requested_states_and_wall(self):
        target = next(t for t in self.frame["targets"] if t["target"] == "X1")
        request = request_for("ruling")
        packet = json.loads((EXAMPLES / "ruling.json").read_text())
        original = packet["factors"]
        check_factors(request, target, original)
        for key, message in (("moving_edges", "Moving-edge"), ("tangent_normalization", "Tangent normalization"),
                             ("insertions", "Insertion product")):
            changed = copy.deepcopy(original)
            changed[key] = {"numerator": [[[0, 0], [1, 1]]], "denominator": [[[0, 0], [1, 1]]]}
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, message):
                check_factors(request, target, changed)
        moved = copy.deepcopy(request)
        moved["insertions"][0][0] = "H"
        with self.assertRaisesRegex(ValueError, "Insertion product"):
            check_factors(moved, target, original)

    def test_profiles_preserve_order_and_dimension(self):
        self.assertEqual(set(exchange.profiles(2, 2)),
                         {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (0, 2)})
        self.assertEqual(list(exchange.profiles(3, -1)), [])

    @unittest.skipUnless(os.environ.get("GKM_PRODUCER"), "Set GKM_PRODUCER under Sage Python")
    def test_native_stabilization(self):
        cache = tempfile.TemporaryDirectory(prefix="gkm-locus-test-")
        self.addCleanup(cache.cleanup)
        paths = {key: str(Path(cache.name) / key) for key in
                 ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME")}
        for path in paths.values():
            Path(path).mkdir()
        (Path(paths["DOT_SAGE"]) / "admcycles").mkdir()
        env = patch.dict(os.environ, paths)
        env.start()
        self.addCleanup(env.stop)
        from sage.all import PolynomialRing, QQ
        from admcycles.admcycles import set_online_lookup, set_online_lookup_default
        set_online_lookup(False)
        set_online_lookup_default(False)
        parallel = request_for("parallel")
        marked = request_for("chain")
        marked["insertions"][1] = ["unit", 1]
        zero = request_for("chain")
        zero["insertions"][0] = ["unit", 2]
        with tempfile.TemporaryDirectory() as tmp:
            request, output = Path(tmp) / "request.json", Path(tmp) / "output.json"
            command = [sys.executable, "-B", exchange.__file__, str(request), "--producer",
                       os.environ["GKM_PRODUCER"], "--output", str(output)]
            for pattern, nterms, aut in [(request_for("chain"), 3, 2), (parallel, 9, 2),
                                         (request_for("ruling"), 2, 2), (marked, 1, 2), (zero, 0, 2)]:
                with self.subTest(pattern=pattern):
                    request.write_text(json.dumps(pattern))
                    subprocess.run(command, check=True, capture_output=True)
                    packet = json.loads(output.read_bytes())
                    self.assertEqual((len(packet["terms"]), packet["automorphism_denominator"]),
                                     (nterms, aut))
                    for name in ("chain", "parallel", "ruling"):
                        if pattern == request_for(name):
                            self.assertEqual(output.read_bytes(), (EXAMPLES / (name + ".json")).read_bytes())
                    terms = list(exchange.stabilized_terms(packet))
                    top = 3*pattern["genus"] - 3 + len(pattern["insertions"])
                    field = PolynomialRing(QQ, names=("x", "y")).fraction_field()
                    integral = sum((c * cls.evaluate() for term, (c, cls) in zip(packet["terms"], terms)
                                    if term["codimension"] == top), field.zero())
                    self.assertEqual(integral, exchange.field_value(field, packet["native_integral"]))
            packet["automorphism_denominator"] = 1
            output.write_text(json.dumps(packet))
            check = subprocess.run(command + ["--check"], capture_output=True, text=True)
            self.assertNotEqual(check.returncode, 0)
            self.assertIn("differs from native recomputation", check.stderr)


if __name__ == "__main__":
    unittest.main()
