"""Small exact tests for the canonical stationary search, no Sage or Lean."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod
import unittest

from blowup_canonical_requests import rows
from blowup_stationary_series import Series, degrees, evaluate
from blowup_stationary_vertices import at


class Stationary(unittest.TestCase):
    def test_vertices(self):
        for tag in ("X1", "X2"):
            series = Series(tag, (11,-3), 12)
            local = series.local
            for p in range(len(local.tangent)):
                flags = [(v,d) for u,v in local.weight if u == p for d in (1,2)]
                for n in range(1,5):
                    for inc in combinations_with_replacement(flags,n):
                        xs = tuple(sorted(series.flags[p,v]*d for v,d in inc))
                        vertex = series.vertex(p,xs)
                        for g in range(3):
                            direct = evaluate(local.vertex((p,g,inc),()),series.direction)
                            self.assertEqual(at(vertex,n+g-1),direct,(tag,p,g,inc))

    def test_connected(self):
        # Compare log and its marked derivatives with explicitly connected
        # partitions before cancellation between toric orbit degree vectors.
        for tag in ("X1","X2"):
            s = Series(tag, (11,-3), 4)
            local = s.local
            direct = defaultdict(Q)
            colors = {uv:i for i,(uv,_) in enumerate(s.frame)}
            for beta in degrees(local.energy,4):
                if not any(beta):
                    continue
                for nodes, edge in local.graphs(beta):
                    ds = [0]*len(colors)
                    scalar = evaluate(edge,s.direction)
                    for p,g,flags in nodes:
                        scalar *= evaluate(local.vertex((p,g,flags),()),s.direction)
                        for v,d in flags:
                            if p < v:
                                ds[colors[p,v]] += d
                    direct[tuple(ds),0] += scalar
                    for j,a in enumerate(s.labels,1):
                        direct[tuple(ds),j] += scalar*sum(
                            (2*g-2+len(flags))*s.lifts[p][a] for p,g,flags in nodes)
            for ds, block in s.connected():
                for j,f in enumerate(block):
                    self.assertEqual(at(f,s.energy(ds)+1),direct[ds,j],(tag,ds,j))

    def test_marked_placement(self):
        s = Series("X1", (11,-3), 4)
        # Includes one-flag unstable vertices and repeated point insertions.
        for nodes, edge in s.local.graphs((1,1)):
            if not any(p == 0 for p,g,inc in nodes):
                continue
            w = evaluate(edge,s.direction)
            base = w*prod(evaluate(s.local.vertex(node,()),s.direction) for node in nodes)
            a = sum(s.lifts[p]["pt"]*sum(s.flags[p,v]*d for v,d in inc) for p,g,inc in nodes)
            for label in ("pt","H","E1"):
                m = 2 if label=="pt" else 3
                b = sum(s.lifts[p][label]*(2*g-2+len(inc)) for p,g,inc in nodes)
                answer = Q(0)
                for marks in product(range(len(nodes)), repeat=m+1):
                    z = w*s.lifts[nodes[marks[0]][0]][label]
                    z *= prod(s.lifts[nodes[i][0]]["pt"] for i in marks[1:])
                    if z:
                        for k,node in enumerate(nodes):
                            psi = ((1,) if k==marks[0] else ()) + (0,)*marks[1:].count(k)
                            z *= evaluate(s.local.vertex(node,psi),s.direction)
                        answer += z
                self.assertEqual(answer,base*a**m*(b+m*s.lifts[0][label]))

    def test_assignment(self):
        for tag, weights, n in [("X1",(1,2),136),("X2",(1,1,1),1805)]:
            want = set()
            for b in product(range(13),repeat=len(weights)):
                e = sum(x*y for x,y in zip(b,weights))
                if 1 <= e <= 12:
                    for name in ["pt","N","H","E1"] + (["E2"] if tag=="X2" else []):
                        want.add((b,name))
            assigned = list(rows(tag))
            for r in assigned:
                q = r["query"]
                want.remove((tuple(q["class"]),r["sector"]))
                marks = q["insertions"]
                self.assertEqual(sum(k+{"H":1,"E1":1,"E2":1,"pt":2}[a] for a,k in marks),
                                 r["energy"]+1+len(marks))
                if r["route"]=="new":
                    self.assertGreater(len(marks),2)
            self.assertFalse(want)
            self.assertEqual(sum(r["route"]=="new" for r in assigned),n)

    def test_reject(self):
        for direction, bound, point in [((11,-3),13,0),((11,-3),4,5),((0,-3),4,0)]:
            with self.assertRaises((ValueError,ZeroDivisionError)):
                Series("X1",direction,bound,point)


if __name__ == "__main__":
    unittest.main()
