"""Locate shared proof constructions without identifying theorems on lexical evidence."""
import csv
from collections import defaultdict
import hashlib
import re

from inventory import BASE, RCG, ROOT, blobs, mask_comments, source_text

HEAD = re.compile(r"^(?:@\[[^\n]*?\][ \t]*)*(?:(?:private|local|protected|noncomputable|scoped|unsafe)\s+)*"
                  r"(theorem|lemma|def|instance|abbrev)\s+([^\s:{(\[]+)")
WINDOW = 8

def digest(lines):
    return hashlib.sha256("\n".join(lines).encode()).hexdigest()

def main():
    bodies, blocks = defaultdict(list), defaultdict(list)
    for path, data in blobs():
        if not path.startswith(RCG + "/"):
            continue
        lines = mask_comments(source_text(data)).split("\n")
        heads = []
        for i, line in enumerate(lines):
            if m := HEAD.match(line):
                heads.append((i,m[1],m[2]))
        for ix, (i, kind, name) in enumerate(heads):
            limit = heads[ix+1][0] if ix+1 < len(heads) else len(lines)
            assign = next((k for k in range(i,limit) if re.search(r":= (?:by\b|\S+)\s*$",lines[k])
                           and (k == i or lines[k].startswith((" ", "\t")))), None)
            if assign is None:
                continue
            end = assign+1
            while end < limit and (not lines[end].strip() or lines[end][0].isspace()):
                end += 1
            logical = [(k+1, " ".join(lines[k].split())) for k in range(assign+1,end) if lines[k].strip()]
            if len(logical) >= 3:
                head_rhs = lines[assign].rsplit(":=",1)[1].strip()
                body = [head_rhs]+[l for _,l in logical]
                bodies[(kind,digest(body),len(body))].append((path,name,assign+1))
            for n in range(len(logical)-WINDOW+1):
                group = logical[n:n+WINDOW]
                blocks[digest([s for _,s in group])].append((path,name,group[0][0]))
    out = ROOT/"reduction/baseline"
    for filename, collection, fields in (
        ("repeated-bodies.tsv", bodies, ["kind","sha256","logical_lines"]),
        ("repeated-passages.tsv", blocks, ["sha256"])):
        with (out/filename).open("w",encoding="utf8",newline="") as file:
            w = csv.writer(file,delimiter="\t",lineterminator="\n")
            w.writerow(fields+["module_path","declaration","line"])
            for key, matches in sorted(collection.items()):
                if len({(p,n) for p,n,_ in matches}) < 2:
                    continue
                for match in matches:
                    w.writerow([*(key if isinstance(key,tuple) else [key]),*match])
    hits = [k for k,v in bodies.items() if len({(p,n) for p,n,_ in v})>1]
    print(len(hits),"repeated body groups.")
    for k in sorted(hits,key=lambda k:(k[2]-1)*(len(bodies[k])-1),reverse=True)[:20]:
        values = bodies[k]
        print(k[2],len(values),[(p.rsplit("/",1)[1],n) for p,n,_ in values[:3]])
if __name__ == "__main__":
    main()
