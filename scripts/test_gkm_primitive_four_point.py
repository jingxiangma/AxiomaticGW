#!/usr/bin/env python3
"""Exact request coverage and counterexamples for the primitive four-point replay."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from gkm_primitive_four_point import REQUESTS, emit

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "environments/gkm-primitive-four-point.json"
REPLAY = ROOT / "AxiomaticGW/GKM/Fixtures/PrimitiveFourPointReplay.lean"


class PrimitiveFourPointTests(unittest.TestCase):
    def setUp(self):
        self.raw = REPORT.read_bytes()
        self.report = json.loads(self.raw)

    def test_canonical_frame(self):
        self.assertEqual(emit(self.raw), REPLAY.read_text())
        self.assertEqual([len(r) for r in REQUESTS.values()], [2, 2, 4])
        self.assertEqual(len({(c['target'], tuple(c['class'])) for c in self.report['cases']}), 6)
        self.report['cases'].reverse()
        # The provenance digest identifies the input bytes. The semantic row order is fixed.
        def without_digest(source):
            return [line for line in source.splitlines() if not line.startswith('Report SHA256:')]
        self.assertEqual(without_digest(emit(json.dumps(self.report).encode())),
                         without_digest(emit(self.raw)))

    def test_missing_duplicate_and_changed_insertion(self):
        for edit in ('missing', 'duplicate', 'first insertion', 'cotangent power'):
            with self.subTest(edit=edit):
                report = copy.deepcopy(self.report)
                cases = report['cases']
                if edit == 'missing':
                    cases.pop()
                elif edit == 'duplicate':
                    cases.append(cases[-1])
                elif edit == 'first insertion':
                    cases[0]['labels'][0] = 'H'
                else:
                    cases[0]['powers'][-1] = 1
                with self.assertRaisesRegex(ValueError, 'request'):
                    emit(json.dumps(report).encode())

    def test_kernel_rejects_wrong_symbolic_value_and_curve(self):
        shifted = copy.deepcopy(self.report)
        # Both 3x-6y and 4x-6y specialize to zero at the ordinary origin.
        shifted['cases'][1]['equivariant']['numerator'][1][1] = [4, 1]
        swapped = copy.deepcopy(self.report)
        # The E1^3 evaluations on the two exceptional curves are -1 and 0.
        for field in ('ordinary', 'equivariant'):
            lhs, rhs = swapped['cases'][4], swapped['cases'][5]
            lhs[field], rhs[field] = rhs[field], lhs[field]
        with tempfile.TemporaryDirectory(prefix='gw-four-point-test-') as folder:
            def compile_claim(name, raw):
                path = Path(folder) / (name + '.lean')
                path.write_text(emit(raw))
                return subprocess.run(['lake', 'env', 'lean', '--threads=1', str(path)],
                                      cwd=ROOT, text=True, capture_output=True, timeout=240)
            control = compile_claim('valid', self.raw)
            self.assertEqual(control.returncode, 0, control.stdout + control.stderr)
            for name, report in [('changed_polynomial', shifted), ('swapped_curves', swapped)]:
                with self.subTest(forgery=name):
                    rejected = compile_claim(name, json.dumps(report).encode())
                    diagnostics = rejected.stdout + rejected.stderr
                    self.assertNotEqual(rejected.returncode, 0, diagnostics)
                    self.assertIn('unsolved goals', diagnostics)
                    self.assertNotIn('unknown module', diagnostics)
                    self.assertNotIn('maximum number of heartbeats', diagnostics)


if __name__ == '__main__':
    unittest.main()
