"""Compare exported kernel types and axioms for an explicit list of original declarations."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import sys

def rows(path):
    with path.open(encoding="utf8") as stream:
        return {r["name"]:r for r in map(json.loads,stream)}

def digest(data):
    text=json.dumps(data,ensure_ascii=False,sort_keys=True,separators=(",",":"))
    return hashlib.sha256(text.encode("utf8")).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("before",type=Path)
    p.add_argument("after",type=Path)
    p.add_argument("names",type=Path,help="JSON array of public or private declaration names")
    p.add_argument("output",type=Path)
    args=p.parse_args()
    before,after=rows(args.before),rows(args.after)
    names=json.loads(args.names.read_text(encoding="utf-8-sig"))
    if not names or len(set(names))!=len(names):
        raise ValueError("A comparison requires a nonempty collection of distinct original declarations")
    fields=["kind","universes","type","type_constants","definiens","axioms"]
    result={}
    for name in names:
        if name not in before or name not in after:
            result[name]={"equal":False,"cause":"missing declaration"}
            continue
        x,y=before[name],after[name]
        changed=[k for k in fields if x[k]!=y[k]]
        result[name]={"equal":not changed,"changed_fields":changed,"kind":x["kind"],
                      "kernel_type_sha256_before":digest(x["type"]),"kernel_type_sha256_after":digest(y["type"]),
                      "universe_parameters":x["universes"],"axioms_before":x["axioms"],"axioms_after":y["axioms"],
                      "type_constants":x["type_constants"],"definiens_sha256":digest(x["definiens"]) if x["definiens"] is not None else None}
    args.output.mkdir(parents=True,exist_ok=True)
    for label,obj in [("before",before),("after",after)]:
        archive=b"".join((json.dumps(obj[n],ensure_ascii=False,separators=(",",":"))+"\n").encode("utf8")
                          for n in names if n in obj)
        (args.output/(label+".jsonl.gz")).write_bytes(gzip.compress(archive,mtime=0))
    success=all(r["equal"] for r in result.values())
    (args.output/"comparison.json").write_text(json.dumps({"equal":success,"declarations":result},ensure_ascii=False,indent=2)+"\n",encoding="utf8")
    print(f"{sum(r['equal'] for r in result.values())}/{len(names)} exact kernel comparisons")
    for name,row in result.items():
        if not row["equal"]: print(name,row.get("changed_fields",row.get("cause")))
    sys.exit(0 if success else 1)
if __name__=="__main__":
    main()
