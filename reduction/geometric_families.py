"""Measure the union of repeated passages and the use of actual geometric hypotheses."""
from collections import Counter, defaultdict
from pathlib import Path
from array import array
import csv
import json
import re
import sys

from freeze import DECL
from inventory import BASE, ROOT, RCG, blobs, mask_comments, source_text, save_json

SIZE = 8
def main():
    out=ROOT/"reduction/baseline"
    groups={}
    alphabet={}
    passages={}
    starts=defaultdict(list)
    kinds=Counter()
    instance_bodies=defaultdict(list)
    for name,data in blobs(BASE):
        if not name.startswith(RCG+"/"): continue
        short=name.removeprefix(RCG+"/").removesuffix(".lean")
        src=mask_comments(source_text(data))
        lines=src.splitlines()
        for match in DECL.finditer(src):
            if match[1]!="instance": continue
            tail=src[match.start():]
            end=re.search(r"\n(?=\S)",tail)
            block=tail[:end.start() if end else len(tail)].rstrip()
            kinds["named_instance_declarations"]+=1
            kinds["named_instance_physical_span"]+=len(block.splitlines())
            rhs=re.split(r":=|\bwhere\b",block,maxsplit=1)
            if len(rhs)==2:
                expr=" ".join(rhs[1].split())
                instance_bodies[expr].append((short,match[2],len(block.splitlines())))
        lines_id, coordinates = array("I"),array("I")
        for ln,value in enumerate(lines,1):
            value=" ".join(value.split())
            if not value: continue
            lines_id.append(alphabet.setdefault(value,len(alphabet)+1))
            coordinates.append(ln)
        words=lines_id.tobytes()
        groups[short]=(lines_id,coordinates)
        for i in range(len(lines_id)-SIZE+1):
            key=words[4*i:4*(i+SIZE)]
            if key in passages:
                if key not in starts:
                    starts[key].append(passages[key])
                starts[key].append((short,i))
            else:
                passages[key]=(short,i)
    covered={short:bytearray(len(ids)) for short,(ids,_) in groups.items()}
    repeated={short:bytearray(len(ids)) for short,(ids,_) in groups.items()}
    cross={short:bytearray(len(ids)) for short,(ids,_) in groups.items()}
    for key,sites in starts.items():
        seen=set(p for p,_ in sites)
        for j,(p,i) in enumerate(sites):
            repeated[p][i:i+SIZE]=b"\1"*SIZE
            if j: covered[p][i:i+SIZE]=b"\1"*SIZE
            if len(seen)>1: cross[p][i:i+SIZE]=b"\1"*SIZE
    with (out/"repeated-ranges.tsv").open("w",encoding="utf8",newline="") as f:
        w=csv.writer(f,delimiter="\t",lineterminator="\n")
        w.writerow(["module","first_line","last_line","participating_code_lines"])
        for p,mask in sorted(repeated.items()):
            coord=groups[p][1]
            for m in re.finditer(b"\1+",mask): w.writerow([p,coord[m.start()],coord[m.end()-1],m.end()-m.start()])
    inst=[]
    for s,vs in instance_bodies.items():
        if len(vs)<2: continue
        spans=sum(length for _,_,length in vs)
        inst.append(dict(rhs=s,sites=len(vs),lines=spans,examples=vs[:4]))
    inst.sort(key=lambda x:x["lines"],reverse=True)
    save_json(out/"repeated-instance-constructions.json",inst)
    geom=re.compile("Cartan|Geometric|Borel|Torus|LieAlgebra|Tangent|Coroot|RootHom|RootSubgroup|AlgebraicLevi|FundamentalGroup|Iwasawa")
    def totals(names):
        names=list(names)
        return dict(modules=len(names),code=sum(len(groups[n][0]) for n in names),
                    participating=sum(repeated[n].count(1) for n in names),
                    external_match=sum(cross[n].count(1) for n in names),
                    later_occurrences_union=sum(covered[n].count(1) for n in names))
    summary=dict(all=totals(groups),geometric_name_family=totals(n for n in groups if geom.search(n)),
                 geometric_name_pattern=geom.pattern,minimum_passage=SIZE,
                 named_instances=kinds,most_frequent_instance_rhs=inst[:20])
    save_json(out/"geometric-families.json",summary)
    print({k:v for k,v in summary.items() if k!="most_frequent_instance_rhs"})
    for i in inst[:12]: print(i["sites"],i["lines"],i["rhs"][:120])
if __name__=="__main__":main()
