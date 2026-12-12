"""Rank project-wide mathematical foundations and compare whole developments up to family notation."""
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
import csv
import json
import re
from freeze import DECL, header
from inventory import ROOT, RCG, blobs, mask_comments, source_text, save_json

def main():
    out = ROOT/"reduction/baseline"
    with (out/"modules.tsv").open(encoding="utf8") as stream:
        rows = {r["module"]:r for r in csv.DictReader(stream,delimiter="\t") if r["module"]}
    library = {n for n,r in rows.items() if r["category"]=="ABPTV-library"}
    graph = {n:{m for m in r["imports"].split() if m in rows} for n,r in rows.items()}
    parents = defaultdict(set)
    for n,imports in graph.items():
        for m in imports:
            parents[m].add(n)
    @cache
    def users(n):
        return {n}.union(*(users(m) for m in parents[n]))
    @cache
    def depth(n):
        return max((depth(m)+1 for m in graph[n]),default=0)
    entries = []
    for n in library:
        up = users(n)&library
        entries.append((n,len(graph[n]&library),len(parents[n]&library),len(up),
                        sum(int(rows[m]["physical"]) for m in up),depth(n)))
    entries.sort(key=lambda r:(-r[3],r[0]))
    with (out/"project-foundations.tsv").open("w",encoding="utf8",newline="") as f:
        writer=csv.writer(f,delimiter="\t",lineterminator="\n")
        writer.writerow(["module","direct_project_prerequisites","direct_project_users","transitive_project_users_including_self","physical_lines_in_using_modules","longest_internal_import_chain_below"])
        writer.writerows(entries)
    widths=Counter()
    overlaps=defaultdict(set)
    total=Counter()
    sigs={}
    # Ignore comment and layout differences; keep operations, polarities, numerical factors
    # and root signs. Only explicit classical-family names and subscript indices are normalized.
    def normalized(line):
        line=re.sub(r"(?i)type[ABCD](?=[A-Z_]|[^A-Za-z]|$)", "classicalType",line)
        line=re.sub(r"(?i)(original|classical|lie|cartan|compact|rank)([ABCD])(?=[A-Z_]|[^A-Za-z]|$)",r"\1Family",line)
        line=re.sub(r"[₀-₉]+","ₓ",line)
        return " ".join(line.split())
    for path,data in blobs():
        if not path.startswith(RCG+"/"):continue
        name=path[5:-5].replace("/",".")
        masked=mask_comments(source_text(data))
        starts=[0]+[m.end() for m in re.finditer("\n",masked)]
        lines=masked.splitlines()
        nonblank={i for i,v in enumerate(lines) if v.strip()}
        typed=set();body=set();theorems=0
        for m in DECL.finditer(masked):
            if m[1] not in ("theorem","lemma"):continue
            import bisect
            begin=bisect.bisect_right(starts,m.start())-1
            # A top-level command after this declaration ends it. Its doc comments are already masked.
            end=begin+1
            while end<len(lines) and (not lines[end].strip() or lines[end][0].isspace() or lines[end].startswith((":=","|"))):
                end+=1
            e=starts[end] if end<len(starts) else len(masked)
            delim=header(masked[m.start():e],m.end()-m.start())
            if delim is None:continue
            assigned=bisect.bisect_right(starts,m.start()+delim)-1
            typed.update(range(begin,assigned+1));body.update(range(assigned+1,end))
            theorems+=1
        typed &= nonblank;body &= nonblank;body -= typed
        total.update({"files":1,"theorems_with_recognized_boundary":theorems,"nonblank_noncomment":len(nonblank),
                      "theorem_header_lines":len(typed),"lines_strictly_after_header_in_proofs":len(body),
                      "other_nonblank_noncomment_lines":len(nonblank-typed-body)})
        # For this comparison, use proof lines alone. A shingle cannot cross two proofs.
        window=[]
        keys=set()
        for i,line in enumerate(lines):
            if i not in nonblank:continue
            if i not in body:
                window=[];continue
            window.append(normalized(line))
            if len(window)>6:window.pop(0)
            if len(window)==6:keys.add(tuple(window))
        widths[name]=len(keys)
        for key in keys:overlaps[key].add(name)
    pair=Counter()
    for sharing in overlaps.values():
        if not 2<=len(sharing)<=15:continue
        from itertools import combinations
        pair.update(combinations(sorted(sharing),2))
    near=[]
    for (a,b),v in pair.most_common():
        if v<10:break
        near.append((a,b,v,widths[a],widths[b],round(v/min(widths[a],widths[b]),3)))
    with (out/"parallel-proofs.tsv").open("w",encoding="utf8",newline="") as f:
        writer=csv.writer(f,delimiter="\t",lineterminator="\n")
        writer.writerow(["module_a","module_b","shared_distinct_six_line_proof_passages","passages_in_a","passages_in_b","fraction_of_smaller_set"])
        writer.writerows(near)
    totals = dict(total)
    totals.update({"modules_without_ABPTV_prerequisites":sum(not row[1] for row in entries),"long_parallel_module_pairs":len(near)})
    save_json(out/"proof-footprint.json",totals)
    print(json.dumps(totals))
    for a,b,count,wa,wb,frac in near[:12]:
        print(a.split(".")[-1],b.split(".")[-1],count,frac)

if __name__=="__main__":
    main()
