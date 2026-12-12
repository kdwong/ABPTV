"""Map geometric source modules to the numbered assertions that import them."""
import csv
import json
import re
from collections import Counter,defaultdict
from functools import cache
from pathlib import Path
from inventory import ROOT, save_json

def main():
    out=ROOT/"reduction/baseline"
    with (out/"modules.tsv").open(encoding="utf8") as f:modules={r["module"]:r for r in csv.DictReader(f,delimiter="\t") if r["module"]}
    entries=json.loads((out/"numbered-entries.json").read_text(encoding="utf8"))
    declarations=json.loads((out/"declarations.json").read_text(encoding="utf8"))
    pattern=re.compile(json.loads((out/"geometric-families.json").read_text(encoding="utf8"))["geometric_name_pattern"])
    lib={m for m,r in modules.items() if r["category"]=="ABPTV-library"}
    geo={m for m in lib if pattern.search(m.split(".")[-1])}
    @cache
    def closure(m):
        return frozenset([m]).union(*(closure(n) for n in modules[m]["imports"].split() if n in modules and modules[n]["category"]!="vendor"))
    def count(ms):
        return {"modules":len(ms),"physical":sum(int(modules[m]["physical"]) for m in ms)}
    usage=defaultdict(set);results={}
    for num,rec in entries.items():
        ms=set().union(*(closure(declarations[n]["module"]) for n in rec["witnesses"] if n in declarations))&lib
        for m in ms:usage[m].add(num)
        results[num]={"all":count(ms),"geometric":count(ms&geo)}
    section={m:{n.split('.')[0] for n in usage[m]} for m in lib}
    sections={}
    for s in map(str,range(1,15)):
        group={m for m,ns in section.items() if s in ns}
        only={m for m in group if section[m]=={s}}
        sections[s]=dict(all=count(group),geometric=count(group&geo),section_only=count(only),section_only_geometric=count(only&geo))
    detail={}
    for n in sorted(entries,key=lambda n:list(map(int,n.split(".")))):
        g={m for m in geo if usage[m]=={n}}
        if g:detail[n]=count(g)
    with (out/"paper-module-uses.tsv").open("w",encoding="utf8",newline="") as f:
        w=csv.writer(f,delimiter="\t",lineterminator="\n")
        w.writerow(["module","physical","geometric_filename","paper_witness_imports"])
        for m in sorted(lib):
            w.writerow([m,modules[m]["physical"],m in geo," ".join(sorted(usage[m],key=lambda n:list(map(int,n.split(".")))))])
    save_json(out/"paper-geometry.json",dict(scope="Import closure of the principal witnesses assigned to each numbered entry.",all_geometric=count(geo),with_witness=count({m for m in geo if usage[m]}),without_witness=count({m for m in geo if not usage[m]}),entries=results,sections=sections,exclusive_numbered_geometric=detail))
    print("Geometry:",count(geo),"without witness",count({m for m in geo if not usage[m]}))
    print("Sections:",[(s,row["geometric"]["physical"],row["section_only_geometric"]["physical"]) for s,row in sections.items()])
    print("Numbered geometry:",sorted(((v["geometric"]["physical"],n,v["geometric"]["modules"]) for n,v in results.items()),reverse=True)[:12])
if __name__=="__main__":main()
