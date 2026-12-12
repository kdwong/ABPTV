"""Count the references in the stored Lean types and proofs of the numbered principal theorems."""
import argparse
import csv
import gzip
import json
from pathlib import Path
from inventory import ROOT,save_json

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("roots",nargs="+")
    args=parser.parse_args()
    records={r["name"]:r for r in map(json.loads,args.export.read_text(encoding="utf8").splitlines())}
    with (ROOT/"reduction/baseline/modules.tsv").open(encoding="utf8") as f:
        counts={r["module"]:int(r["physical"]) for r in csv.DictReader(f,delimiter="\t") if r["category"]=="ABPTV-library"}
    results={};unions=set()
    for n in args.roots:
        root="Langlands.RealCoveringGroups."+n
        seen=set();stack=[root]
        while stack:
            name=stack.pop()
            if name in seen:continue
            seen.add(name);r=records[name]
            stack.extend(r["type"]);stack.extend(r["value"] or [])
        unions|=seen
        mods=sorted({records[m]["module"] for m in seen})
        results[n]=dict(declarations=len(seen),modules=len(mods),module_lines=sum(counts.get(k,0) for k in mods),
                        module_names=mods,used_named_parameters=records[root]["used_parameters"],
                        direct_sorry_sites=sorted(m for m in seen if records[m]["sorry"]))
    ms={records[m]["module"] for m in unions}
    data=dict(roots=results,union=dict(declarations=len(unions),modules=len(ms),module_lines=sum(counts.get(k,0) for k in ms)),
              imported=dict(declarations=len(records),modules=len({r["module"] for r in records.values()})))
    args.output.mkdir(parents=True,exist_ok=True)
    save_json(args.output/"support.json",data)
    (args.output/"original-reference-graph.jsonl.gz").write_bytes(gzip.compress(args.export.read_bytes(),mtime=0))
    print({n:(v["declarations"],v["modules"],v["module_lines"]) for n,v in results.items()},data["union"])
if __name__=="__main__":main()
