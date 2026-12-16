"""Check static imports of documented GKM replays without building Lean targets."""

import re
import unittest
from unittest.mock import patch

import gkm_nonzero_descendants as nonzero
import gkm_primitive_cubic as cubic
import gkm_primitive_cubic_query as query
import gkm_primitive_cubic_replay as replay
import gw_query
from gkm_research_query import incoming_claim

GUIDE = nonzero.ROOT / "notes/references/GKMNonzeroDescendants.md"
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)", re.M)


def closure(targets):
    """Follow project imports and include the external modules they import directly."""
    seen = set()
    pending = set(targets)
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        if module.startswith("AxiomaticGW"):
            path = nonzero.ROOT / (module.replace(".", "/") + ".lean")
            pending.update(IMPORT.findall(path.read_text()))
    return seen


class ProofGenerated(Exception):
    """Stop once the ordinary proof text is ready, before any check or receipt."""


class OfflineBuild(unittest.TestCase):
    def ordinary_imports(self, request):
        # Feed the archived value to the emitter in place of the evaluator.
        # The proof call always raises, so this cannot report a successful replay.
        num, den = incoming_claim(request, nonzero.REPORT.read_bytes())["ordinary"]
        with patch.object(gw_query, "lean", side_effect=[f"GW_RAT {num} {den}", ProofGenerated]) as lean:
            with self.assertRaises(ProofGenerated):
                gw_query.reconstruct(request, gkm_report=nonzero.REPORT)
        return {name for call in lean.call_args_list for name in IMPORT.findall(call.args[0])}

    def test_documented_build_covers_generated_imports(self):
        guide = GUIDE.read_text().replace("\\\n", " ")
        scalar, packet = re.findall(r"^lake .*? build (.+)$", guide, re.M)
        scalar_modules = closure(scalar.split())
        self.assertIn(nonzero.OWNER, scalar_modules)
        claims = nonzero.claims(nonzero.REPORT.read_bytes())
        self.assertFalse(set(IMPORT.findall(claims)) - scalar_modules)
        modules = closure(packet.split())
        for target, (beta, label) in nonzero.CASES.items():
            with self.subTest(target=target):
                request = {"target": target, "genus": 2, "class": beta, "insertions": [[label, 3]]}
                raw = cubic.serialized(cubic.calibration(target))
                data = cubic.exchange.packet(target, cubic.ORDER, cubic.ENERGY[target], raw)
                source, _ = replay.certificate_source(data, raw)
                required = set(IMPORT.findall(source + query.POWER_IMPORTS + nonzero.NATIVE_IMPORTS))
                required.update(self.ordinary_imports(request))
                self.assertFalse(required - modules)


if __name__ == "__main__":
    unittest.main()
