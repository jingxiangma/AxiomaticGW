#!/usr/bin/env python3
"""Check full symmetric basis coverage and reject false primitive four-primary claims."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from gkm_primitive_four_point_basis import REQUESTS, emit

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / 'environments/gkm-primitive-four-point-basis.json'
REPLAY = ROOT / 'AxiomaticGW/GKM/Fixtures/PrimitiveFourPointBasisReplay.lean'


class PrimitiveFourPointBasisTests(unittest.TestCase):
    def setUp(self):
        self.raw = REPORT.read_bytes()
        self.report = json.loads(self.raw)

    def test_exact_sorted_coverage(self):
        self.assertEqual(emit(self.raw), REPLAY.read_text())
        self.assertEqual([len(frame) for frame in REQUESTS.values()], [15, 70, 210])
        self.report['cases'].reverse()
        altered = emit(json.dumps(self.report).encode()).splitlines()
        saved = REPLAY.read_text().splitlines()
        self.assertEqual([line for line in altered if not line.startswith('Report SHA256:')],
                         [line for line in saved if not line.startswith('Report SHA256:')])
        self.report['cases'].pop()
        with self.assertRaisesRegex(ValueError, 'coverage'):
            emit(json.dumps(self.report).encode())

    def test_kernel_rejects_character_and_equal_energy_forgery(self):
        changed = copy.deepcopy(self.report)
        plane = next(c for c in changed['cases'] if c['target'] == 'X0' and c['labels'] == ['pt'] * 4)
        # This alters the x² coefficient of the full equivariant result, preserving its zero constant.
        plane['equivariant']['numerator'][-1][1] = [2, 1]
        equivalent = copy.deepcopy(self.report)
        for c in equivalent['cases']:
            if c['target'] == 'X0' and c['labels'] in (['H', 'H', 'pt', 'pt'], ['unit'] * 4):
                polynomial = [[[0, 0], [1, 1]], [[1, 0], [1, 1]]]
                c['equivariant']['denominator'] = polynomial
                if c['ordinary'] == [1, 1]:
                    c['equivariant']['numerator'] = polynomial
        swapped = copy.deepcopy(self.report)
        pair = [next(c for c in swapped['cases'] if c['target'] == 'X2' and c['class'] == beta
                     and c['labels'] == ['E1'] * 4) for beta in ([1, 0, 0], [0, 1, 0])]
        for field in ('equivariant', 'ordinary'):
            pair[0][field], pair[1][field] = pair[1][field], pair[0][field]
        with tempfile.TemporaryDirectory(prefix='gw-primitive-basis-') as folder:
            for target, fake in [('X0', changed), ('X2', swapped)]:
                with self.subTest(target=target):
                    for valid, report in [(True, equivalent if target == 'X0' else self.report), (False, fake)]:
                        path = Path(folder) / f'{target}_{valid}.lean'
                        path.write_text(emit(json.dumps(report).encode(), {target}))
                        result = subprocess.run(['lake', 'env', 'lean', '--threads=1', str(path)],
                                                cwd=ROOT, capture_output=True, text=True, timeout=300)
                        output = result.stdout + result.stderr
                        if valid:
                            self.assertEqual(result.returncode, 0, output)
                        else:
                            self.assertNotEqual(result.returncode, 0, output)
                            self.assertTrue('unsolved goals' in output or 'false' in output, output)
                            self.assertNotIn('unknown module', output)
                            self.assertNotIn('maximum number of heartbeats', output)


if __name__ == '__main__':
    unittest.main()
