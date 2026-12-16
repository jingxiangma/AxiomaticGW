"""Plan checked lower-genus values for the actual signed genus-two pair graphs.

The collector is only a cost heuristic. A cache miss must always fall back
to the certified scalar step. Keys are multisets of (basis, power) pairs.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from blowup_pair_graphs import Contractions, boundary, sort_code, codim, splits, energy


def queries(folder,tag):
    if tag=="X1":
        raw=(folder/"pair-graphs.json").read_bytes()
        if sha256(raw).hexdigest()!="3226015828d38966004238e8f4645610130935bf76c8c9a97ccfa0b9821a417f":
            raise ValueError("Changed ordered graph archive")
        src=json.loads(raw)[tag]
        for r in src["leading"]:
            i=r["index"]
            if i not in (110,188,189,219,220):
                yield f"leading.Leading{i:03}",src["ordered"][i]["query"],r["parts"]
        for j,t in enumerate(src["proper"]):
            if t["parts"] is not None:
                yield f"assembly.Tail{j:03}",t["key"],t["parts"]
    elif tag=="X2":
        raw=(folder/"X2-pair-transfer.json").read_bytes()
        if sha256(raw).hexdigest()!="3d4093b9521c8a7559095d28b4d581a71557e9503e9d843f08bf37b60b44c31b":
            raise ValueError("Changed transfer archive")
        for j,r in enumerate(json.loads(raw)["inputs"]):
            if r["parts"] is not None:
                yield f"affine.Graph{j:04}",r["query"],r["parts"]
    else:
        raise ValueError("Expected a blowup surface")


def power(q):
    return sum(k for _,k in q[2])


class Components:
    def __init__(self,tag):
        self.calc=Contractions(tag)
        self.labels=self.calc.labels
        self.width=len(self.labels)
        self.edges={}
        self.values={}

    def key(self,g,b,marks):
        return g,tuple(b),tuple(sorted(marks,key=lambda m:sort_code(m,self.width)))

    def eligible(self,q):
        g,b,marks=q
        if g not in (0,1):
            return False
        n=len(marks)
        if 2*g+n<3:
            raise ValueError("Unstable low-genus vertex")
        k=power(q)
        return (0<k<=3*g-3+n and
                k+sum(codim(x) for x,_ in marks)==energy(self.calc.target,b)+g-1+n)

    def collect(self,q):
        if q in self.edges:
            return
        if not self.eligible(q):
            raise ValueError("Expected a stable positive-power component")
        # Lean moves the least positive occurrence to position zero
        # by a transposition. The retained rational labels are 1 and 2.
        g,b,marks=q
        m=list(marks)
        pos=next(i for i,(_,p) in enumerate(m) if p)
        m[0],m[pos]=m[pos],m[0]
        old=((m[0][0],m[0][1]-1),)
        fixed=tuple(m[1:3]) if g==0 else ()
        movable=tuple(m[3:] if g==0 else m[1:])
        edges=set()
        def value(child):
            if self.eligible(child):
                if not power(child)<power(q):
                    raise ValueError("Cotangent recursion did not descend")
                self.collect(child)
                edges.add(child)
                return self.values[child]
            return self.calc.vertex(*child)
        total=Q()
        if g==1:
            for u,v,sign in self.calc.states:
                child=self.key(0,b,old+movable+((u,0),(v,0)))
                total+=Q(sign,24)*value(child)
        for mask in range(1,1<<len(movable)):
            one=old+tuple(x for i,x in enumerate(movable) if mask&(1<<i))
            two=fixed+tuple(x for i,x in enumerate(movable) if not mask&(1<<i))
            for a,c in splits(b,2):
                for u,v,sign in self.calc.states:
                    l=value(self.key(0,a,one+((u,0),)))
                    r=value(self.key(g,c,two+((v,0),)))
                    total+=sign*l*r
        # The earlier Python calculation orders the occurrences differently.
        if self.calc.vertex(*q)!=total:
            raise ValueError(("Occurrence-order discrepancy",q,total,self.calc.vertex(*q)))
        self.edges[q]=edges
        self.values[q]=total

    def roots(self,query):
        if query["target"]!=self.calc.tag or query["genus"]!=2 or len(query["insertions"])!=2:
            raise ValueError("Expected an ordered pair on this target")
        b=tuple(query["class"])
        marks=self.key(2,b,[(self.labels.index(x),p) for x,p in query["insertions"]])[2]
        if sum(codim(x)+k for x,k in marks)!=energy(self.calc.target,b)+3:
            raise ValueError("Dimension mismatch")
        roots=set()
        def add(g,b,m):
            q=self.key(g,b,m)
            if self.eligible(q):
                roots.add(q)
        if all(k==1 for _,k in marks):
            kind="product"
            exterior=[(x,0) for x,_ in marks]
            extra=None
        else:
            kind="square"
            j=next(j for j,(_,k) in enumerate(marks) if k>=2)
            x,k=marks[j]
            exterior=[(x,k-2)]
            extra=marks[1-j]
            # The leading correction only uses a three-point rational
            # vertex (zero cotangent capacity) and a genus-two vertex.
        for graph,_ in boundary(kind):
            genera=graph["genus"]
            placements=[[] for _ in genera]
            for (x,d),s,k in zip(exterior,graph["leg_vertices"],graph["leg_psi"]):
                placements[s].append((x,k,d))
            for states in product(self.calc.states,repeat=len(graph["endpoints"])):
                flags=[m.copy() for m in placements]
                for (u,v,_),(a,c),(k,l) in zip(states,graph["endpoints"],graph["half_psi"]):
                    flags[a].append((u,k,0))
                    flags[c].append((v,l,0))
                # Collect both sides even when a zero factor short-circuits
                # the exploration engine. Corrections use all node states.
                for s,g in enumerate(genera):
                    m=tuple((x,k+d) for x,k,d in flags[s])
                    for beta in ([b] if len(genera)==1 else [a for a,_ in splits(b,2)]):
                        if extra is None or len(genera)>1:
                            add(g,beta,m)
                        if extra is None:
                            continue
                        add(g,beta,m+(extra,))
                        for j,(_,k,_) in enumerate(flags[s]):
                            if k:
                                for a,_ in splits(beta,2):
                                    for u,_,_ in self.calc.states:
                                        add(g,a,m[:j]+m[j+1:]+((u,k-1),))
        return roots

    def closure(self,roots):
        seen=set()
        stack=list(roots)
        while stack:
            q=stack.pop()
            if q not in seen:
                self.collect(q)
                seen.add(q)
                stack.extend(self.edges[q])
        return seen

    def slot(self,q):
        g,b,marks=q
        def index(x):
            return self.width-1 if x==2 else x-1 if x>=3 else x
        return (77*g+sum(17**(i+1)*x for i,x in enumerate(b))+
                sum(11**(index(x)+10*p) for x,p in marks))%47


def analyze(folder,tag,selection):
    allrows={name:(q,parts) for name,q,parts in queries(folder,tag)}
    if not selection or len(selection)!=len(set(selection)) or not set(selection)<=allrows.keys():
        raise ValueError("Unknown, empty or repeated graph selection")
    c=Components(tag)
    groups={}
    for i,name in enumerate(selection):
        # Bound temporary memoization on the laptop. Keep the exact scalar
        # dependencies in c.values and c.edges across graph batches.
        if i and i%64==0:
            c.calc.component.cache_clear()
            c.calc._vertex.cache_clear()
        q,parts=allrows[name]
        if c.calc.parts(q)!=[Q(*v) for v in parts]:
            raise ValueError("Signed sources changed for "+name)
        roots=c.roots(q)
        groups[name]=(roots,c.closure(roots))
    return c,groups
