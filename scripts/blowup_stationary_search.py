"""Candidate searches only. Full fixed-graph geometry and kernel checks remain separate."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import sys

from blowup_canonical_requests import TARGETS, rows
from blowup_localization_check import ENV, PINS, require
from blowup_stationary_series import Series

PLAN = {"X1": "f649dedecb82d580e5e48cb7a7f7ad5d9e433ff9532481e9dd00a6bd05c15837",
        "X2": "ea0542e03a706f6e96052a124efe3720f88e4b5ed76e5f4516aca2876258f349"}
CONTROL = {"zero": "d710f97e36fee1f9a30b2e5993af87ee6fb6674c3447b5097c1137d41790ebff",
           "one": "69221d38c429ad7c466d40c03595ac979469171d719bb533fe4afdbb1d1a4a3d"}


def compare_lower(tag, result):
    for g, (name, pin) in enumerate(CONTROL.items()):
        data = (ENV/f"surface-genus-{name}-primary-tables.json").read_bytes()
        require(sha256(data).hexdigest()==pin, "Changed control")
        table, = [r for r in json.loads(data)["cases"] if r["target"] == TARGETS[tag]]
        ref = {tuple(r["curve"]): Q(*r["value"]) for r in table["rows"] if r["energy"]}
        require(table["genus"] == g and set(result) == set(ref), "Wrong curve classes")
        for beta, z in ref.items():
            require(result[beta]["N",g] == z, f"Lower-genus mismatch {tag}, {g}, {beta}")


def search(tag, assignment):
    data = assignment.read_bytes()
    require(sha256(data).hexdigest()==PLAN[tag], "Changed request manifest")
    requests = list(map(json.loads,data.splitlines()))
    require(requests==list(rows(tag)), "Changed assignments")
    owners = {(tuple(r["query"]["class"]), r["sector"]): i
              for i,r in enumerate(requests) if r["route"]=="new"}
    require(len(owners)=={"X1":136,"X2":1805}[tag], "Unassigned or duplicate request")
    experiments = [((11,-3),0), ((13,-5),3 if tag=="X1" else 2)]
    answers = {}
    for direction, point in experiments:
        values = Series(tag,direction,12,point).totals(owners)
        compare_lower(tag, values)
        for (beta,label), i in owners.items():
            z = values[beta][label,2]
            require(z == answers.setdefault(i,z), f"Character/lift dependence {tag} {i}")
        print(tag,direction,point,"controls",2*len(values),"nonzero",
              Counter(requests[i]["sector"] for i,z in answers.items() if z),flush=True)
    return dict(schema=1,target=tag,status="exploratory",bound=12,allocation=PLAN[tag],
                frames=PINS,lower_controls=CONTROL,experiments=experiments,
                ordered=[dict(index=i,query=requests[i]["query"],sector=requests[i]["sector"],
                              candidate=[v.numerator,v.denominator]) for i,v in sorted(answers.items())])


def main():
    tag, folder = sys.argv[1], Path(sys.argv[2])
    result=search(tag,folder/f"{tag}-canonical.jsonl")
    out=folder/f"{tag}-canonical-candidates.json"
    data=(json.dumps(result,separators=(",",":"))+"\n").encode()
    if out.exists():
        require(out.read_bytes()==data,"Changed localization results")
    else:
        with out.open("xb") as f:
            f.write(data)
    print(out,sha256(data).hexdigest())


if __name__ == "__main__":
    main()
