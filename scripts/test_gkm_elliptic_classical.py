#!/usr/bin/env python3
"""Replay all classical one-marked genus-one toric requests, including same-origin counterexamples."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from gkm_elliptic_classical import REQUESTS, emit

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / 'environments/gkm-elliptic-classical.json'
REPLAY = ROOT / 'AxiomaticGW/GKM/Fixtures/EllipticClassicalReplay.lean'


class EllipticClassicalTests(unittest.TestCase):
    def setUp(self):
        self.raw = REPORT.read_bytes()
        self.report = json.loads(self.raw)

    def test_exact_frame_and_input_order(self):
        self.assertEqual(emit(self.raw), REPLAY.read_text())
        self.assertEqual([len(x) for x in REQUESTS.values()], [6, 8, 10])
        self.report['cases'].reverse()
        def claims(source):
            return [l for l in source.splitlines() if not l.startswith('Report SHA256:')]
        self.assertEqual(claims(emit(json.dumps(self.report).encode())), claims(emit(self.raw)))
        self.report['cases'].pop()
        with self.assertRaisesRegex(ValueError, 'coverage'):
            emit(json.dumps(self.report).encode())

    def test_kernel_rejects_equal_ordinary_cotangent_swap(self):
        altered = copy.deepcopy(self.report)
        rows = [next(c for c in altered['cases'] if c['target'] == 'X2' and c['labels'] == [label]
                     and c['powers'] == [1]) for label in ('E1', 'E2')]
        self.assertEqual(rows[0]['ordinary'], rows[1]['ordinary'])
        self.assertNotEqual(rows[0]['equivariant'], rows[1]['equivariant'])
        rows[0]['equivariant'], rows[1]['equivariant'] = rows[1]['equivariant'], rows[0]['equivariant']
        with tempfile.TemporaryDirectory(prefix='gw-elliptic-classical-') as directory:
            for name, report in [('accepted', self.report), ('swapped', altered)]:
                path = Path(directory) / f'{name}.lean'
                path.write_text(emit(json.dumps(report).encode(), {'X2'}))
                checked = subprocess.run(['lake', 'env', 'lean', '--threads=1', str(path)], cwd=ROOT,
                                         text=True, capture_output=True, timeout=300)
                output = checked.stdout + checked.stderr
                if name == 'accepted':
                    self.assertEqual(checked.returncode, 0, output)
                else:
                    self.assertNotEqual(checked.returncode, 0, output)
                    self.assertIn('unsolved goals', output)
                    self.assertNotIn('maximum number of heartbeats', output)


if __name__ == '__main__':
    unittest.main()
