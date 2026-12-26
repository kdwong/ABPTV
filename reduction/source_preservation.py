"""Compare every frozen paper declaration and all local written proof obligations."""
import hashlib,json,re
from collections import Counter
from pathlib import Path
from bisect import bisect_right
from inventory import ROOT,BASE,RCG,source_text,mask_comments,blobs,save_json
from freeze import DECL,header
H=lambda s:hashlib.sha256(s.encode()).hexdigest()
TOK=re.compile(r"(?<![.\w])(?:sorryAx|sorry|admit|axiom)(?![\w'])")
STR=re.compile(r'"""[\s\S]*?"""|r(#+)"[\s\S]*?"\1|"(?:\\.|[^"\\])*"|«[^»]*»')
def examine(rev,decls):
    objs={};obs=[];declarations=Counter()
    need={}
    for n,r in decls.items(): need.setdefault(r["path"],{})[n.split(".")[-1]]=n
    for path,raw in blobs(rev):
        if not path.startswith("lean/") or path.startswith("lean/vendor/"):continue
        src=source_text(raw);mask=mask_comments(src);decl=list(DECL.finditer(mask))
        if path.startswith(RCG+"/"):declarations.update(m[1] for m in decl)
        locs=[m.start() for m in decl]
        for hit in TOK.finditer(STR.sub(lambda m:re.sub(r"[^\n]"," ",m[0]),mask)):
            i=bisect_right(locs,hit.start())-1
            obs.append(dict(path=path,line=1+src.count("\n",0,hit.start()),token=hit[0],
                            owner=decl[i][2] if i>=0 else None))
        for m in decl:
            n=need.get(path,{}).get(m[2].split(".")[-1])
            if not n:continue
            if n in objs:raise ValueError("Ambiguous name: "+n)
            end=header(mask,m.end())
            if end is None:end=mask.find("\n",m.end())
            objs[n]=H(src[m.start():end].strip())
    return objs,obs,declarations
def main():
    out=ROOT/"reduction"
    decls=json.loads((out/"baseline/declarations.json").read_text(encoding="utf8"))
    # Resolve changes of source file by the original fully qualified name.
    files=json.loads((ROOT/"docs/knowledge/paper/lean-dependencies.json").read_text(encoding="utf8"))["lean_files"]
    current={n:{"path":files.get(n,v["path"])} for n,v in decls.items()}
    old,ob,counts=examine(BASE,decls);new,nb,ncounts=examine("WORKTREE",current)
    assert all(n in old and row["header_sha256"] == old[n] for n,row in decls.items())
    source={n:{"path":v["path"],"original":old[n],"reconstructed":new.get(n),"same_written_statement":old[n]==new.get(n)} for n,v in current.items()}
    save_json(out/"current/statement-comparisons.json",source)
    save_json(out/"baseline/proof-obligations.json",ob)
    save_json(out/"current/proof-obligations.json",nb)
    oldset=Counter((x["path"],x["owner"],x["token"]) for x in ob);newset=Counter((x["path"],x["owner"],x["token"]) for x in nb)
    status=dict(identical_headers=sum(r["same_written_statement"] for r in source.values()),total=len(source),
                missing=sorted(set(old)-set(new)),differing_headers=[n for n,v in source.items() if not v["same_written_statement"]],
                previous_obligations=len(ob),current_obligations=len(nb),new_obligations=list((newset-oldset).elements()),
                removed_obligations=list((oldset-newset).elements()),abptv_declaration_counts_before=counts,abptv_declaration_counts_after=ncounts)
    save_json(out/"current/source-preservation.json",status)
    print({k:v for k,v in status.items() if "counts" not in k})
if __name__=="__main__":main()
