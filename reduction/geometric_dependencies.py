"""Measure direct geometric content and the import subtrees supplying the numbered assertions."""
from collections import defaultdict,deque
from functools import cache
import csv,json,re
from inventory import ROOT,RCG,blobs,mask_comments,source_text,save_json

FAMILIES={
 "smooth real group schemes":r"\b(?:realPoints(?:Dimension|Topology|ChartedSpace|Map)|realPoints_lieGroup|IsGeometricMaximalTorus|IsGeometricBorelSubgroup|IsSplitTorus|subgroupSchemePoints|isClosedSubgroupScheme_of_geometricBorel)\b|\bGrp\s*\(Over\b",
 "Lie group differential geometry":r"\b(?:GroupLieAlgebra|LieGroup|IsLieGroupDoubleCover|ModelWithCorners|mfderiv|ContMDiff|ContMDiffAt|lieGroupExp|rootCompactGenerator|IsNormalizedRootRotation)\b|\bLieGroups\.(?:homLieDifferential|lieAlgebraModelEquiv|lieAdjoint(?:Equiv)?)\b",
 "Lie algebra and Cartan geometry":r"\b(?:LieSubalgebra|LieIdeal|IsCartanSubalgebra|IsCartanInvolution|rootSpace|genWeightSpace|derivedSeries|fixedLieSubalgebra|IsKilling|killingForm|IsSl2Triple|IsNormalizedRootHom|IsTriangularizable)\b"
}
def main():
    out=ROOT/"reduction/baseline"
    patterns={k:re.compile(p) for k,p in FAMILIES.items()}
    with (out/"modules.tsv").open(encoding="utf8") as f:rows={r["module"]:r for r in csv.DictReader(f,delimiter="\t") if r["module"]}
    numbered=json.loads((out/"numbered-entries.json").read_text(encoding="utf8"))
    ds=json.loads((out/"declarations.json").read_text(encoding="utf8"))
    direct={};line_hits={};all_library={n for n,r in rows.items() if r["category"]=="ABPTV-library"}
    for p,b in blobs():
        if not p.startswith(RCG+"/"):continue
        n=p[5:-5].replace("/",".")
        lines=mask_comments(source_text(b)).splitlines()
        hits={k:{i for i,s in enumerate(lines,1) if pat.search(s) and not re.match(r"^\s*(?:[a-z]+ )?import ",s)}
              for k,pat in patterns.items()}
        direct[n]={k:len(v) for k,v in hits.items()}
        line_hits[n]=len(set.union(*hits.values()))
    geo={n for n in direct if line_hits[n]}
    def size(ms):return {"modules":len(ms),"physical":sum(int(rows[n]["physical"]) for n in ms)}
    detail={k:{**size({n for n in direct if direct[n][k]}),"explicit_lines":sum(s[k] for s in direct.values())} for k in patterns}
    roots={i:{ds[n]["module"] for n in x["witnesses"] if n in ds} for i,x in numbered.items()}
    graph={n:{k for k in r["imports"].split() if k in rows and rows[k]["category"]!="vendor"} for n,r in rows.items() if r["category"]!="vendor"}
    def contribution(sources):
        graph["<numbered>"]=set(sources)
        reached=set();todo=["<numbered>"];parents=defaultdict(set)
        while todo:
            n=todo.pop()
            if n in reached:continue
            reached.add(n)
            for k in graph[n]:parents[k].add(n);todo.append(k)
        # A module is dominated by m if every chain of imports from a declared witness to it passes through m.
        indegree={n:len(parents[n]) for n in reached}
        dom={};waiting=deque(["<numbered>"])
        while waiting:
            n=waiting.popleft()
            dom[n]=({n}|set.intersection(*(dom[v] for v in parents[n]))) if parents[n] else {n}
            for k in graph[n]:
                indegree[k]-=1
                if not indegree[k]:waiting.append(k)
        if len(dom)!=len(reached):raise ValueError("Import cycle in the frozen programme")
        by=defaultdict(set)
        for n,d in dom.items():
            if n in all_library:
                for m in d:by[m].add(n)
        stats={n:{"whole":size(v),"geometric":size(v&geo)} for n,v in by.items() if n in all_library}
        return sorted(stats.items(),key=lambda x:-x[1]["geometric"]["physical"]),reached&all_library
    collective,area=contribution(set.union(*roots.values()))
    members={}
    for i,ns in roots.items():
        if not ns:continue
        items,ms=contribution(ns)
        members[i]={"geometric":size(ms&geo),"all":size(ms),"principal_import_subtrees":items[:15]}
    summary=dict(criteria=FAMILIES,families=detail,union={**size(geo),"explicit_lines":sum(line_hits.values())},
        inside_assigned_witnesses=size(geo&area),outside_assigned_witnesses=size(geo-area),
        all_numbered_largest_import_subtrees=collective[:100],entries=members)
    save_json(out/"geometric-dependencies.json",summary)
    with (out/"geometric-objects-by-module.tsv").open("w",encoding="utf8",newline="") as f:
        w=csv.writer(f,delimiter="\t",lineterminator="\n")
        w.writerow(["module","physical","direct_lines",*patterns,"imported_by_numbered"])
        for n in sorted(direct):w.writerow([n,rows[n]["physical"],line_hits[n],*(direct[n][k] for k in patterns),n in area])
    print("Union",summary["union"],"outside",summary["outside_assigned_witnesses"],"families",detail)
    for n,r in collective[:12]:print(n.split(".")[-1],r["whole"]["physical"],r["geometric"]["physical"])
    for k in ["4.18","4.20","8.1","12.11"]:print(k,members[k]["geometric"],[(n.split(".")[-1],r["geometric"]["physical"]) for n,r in members[k]["principal_import_subtrees"][:4]])
if __name__=="__main__":main()
