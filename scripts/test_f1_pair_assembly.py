"""Positive and adversarial tests for binding ordered requests to Lean replay units."""
from collections import Counter
from copy import deepcopy
import json
import unittest

from blowup_pair_graphs import first_blowup
from f1_interior_tails import frame, packet
from prepare_f1_pair_assembly import build, validate


class Assembly(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.queries = [{"target": "X1", "genus": 2, "class": list(b), "insertions": list(map(list, m))}
                       for b, m in frame()]
        cls.data = json.loads(json.dumps(first_blowup(packet(cls.queries))))

    def test_schedule(self):
        files, m = build(self.data, self.queries)
        order = m["schedule"]
        self.assertEqual(set(order), set(files))
        self.assertEqual(len(order), len(set(order)))
        self.assertEqual(sorted(i for job in m["jobs"] for i in job["rows"]), list(range(239)))
        self.assertEqual(len(m["jobs"]), 123)
        self.assertEqual(Counter(t["proof"][0] for t in m["dependencies"]),
                         {"prior": 50, "leading": 27, "low": 4, "square": 64, "product": 4})
        for name, src in files.items():
            for line in src.splitlines():
                if line.startswith(("import assembly.", "import leading.")):
                    self.assertLess(order.index(line.split()[1]), order.index(name))
        self.assertIn("theorem claim99", files["assembly.Pair099"])
        self.assertIn("theorem claim106", files["assembly.Pair099"])
        self.assertIn("F1LinePointProduct.accepted", files["assembly.Point"])
        self.assertEqual(files["assembly.Point"].count("(-1, 50)"), 2)

    def test_order_class_and_surface(self):
        for field, value in (("target", "X2"), ("class", [3, 0]),
                             ("insertions", self.queries[106]["insertions"])):
            data = deepcopy(self.data)
            data["ordered"][99]["query"][field] = value
            with self.assertRaisesRegex(ValueError, "Ordered query"):
                validate(data, self.queries)

    def test_cancelling_duplicate(self):
        data = deepcopy(self.data)
        # Invisible after collecting coefficients, even at a nonzero key.
        data["ordered"][99]["cuts"].extend([[25, [1, 2]], [25, [-1, 2]]])
        with self.assertRaisesRegex(ValueError, "Cut occurrence"):
            validate(data, self.queries)

    def test_zero_occurrence(self):
        data = deepcopy(self.data)
        data["ordered"][110]["cuts"].pop()
        with self.assertRaisesRegex(ValueError, "Cut occurrence"):
            validate(data, self.queries)

    def test_invalid_dependency(self):
        for j in (-1, 149):
            data = deepcopy(self.data)
            data["ordered"][99]["cuts"][0][0] = j
            with self.assertRaisesRegex(ValueError, "Invalid proper"):
                validate(data, self.queries)

    def test_graph_integrity(self):
        data = deepcopy(self.data)
        data["leading"].pop()
        with self.assertRaisesRegex(ValueError, "representative"):
            validate(data, self.queries)
        data = deepcopy(self.data)
        data["proper"][69]["parts"].pop()
        with self.assertRaisesRegex(ValueError, "signed graph"):
            validate(data, self.queries)

    def test_shared_parts(self):
        data = deepcopy(self.data)
        plan = validate(data, self.queries)
        j = next(j for j, spec in enumerate(plan) if spec == ("leading", 110))
        parts = data["proper"][j]["parts"]
        parts[0], parts[1] = parts[1], parts[0]
        with self.assertRaisesRegex(ValueError, "Shared ancestor"):
            validate(data, self.queries)

    def test_exact_rational(self):
        for value in ([0, 1], [-1, -2880], [True, 2880]):
            data = deepcopy(self.data)
            data["ordered"][99]["candidate"] = value
            with self.assertRaises(ValueError):
                validate(data, self.queries)
