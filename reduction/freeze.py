"""Freeze the paper's numbered entries, source modules and recorded admission dependencies."""
from __future__ import annotations

from collections import defaultdict
from pathlib import Path
import hashlib
import json
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from inventory import BASE, ROOT, blobs, git, mask_comments, save_json, source_text

OUT = ROOT / "reduction/baseline"
PAPER = "docs/knowledge/paper/"
DECL = re.compile(r"^(?:[ \t]*@\[[^\n]*?\][ \t]*)*(?:(?:private|protected|noncomputable|unsafe|partial|public|local|scoped|nonrec|nonexpose|meta)\s+)*"
                  r"(theorem|lemma|def|abbrev|class|structure|inductive|opaque|axiom|instance)\s+"
                  r"((?:«[^»]+»|[^\W\d][\w'₀-₉′!?]*)(?:\.(?:«[^»]+»|[^\W\d][\w'₀-₉′!?]*))*)", re.M)

def frozen(path):
    return git("show", BASE+":"+path).decode("utf-8-sig")

def paper_catalogue():
    sections = {}
    for i in range(1,15):
        doc = frozen(PAPER+f"{i:02}.md")
        for m in re.finditer(r"(?ms)^#{2,3} (\S+) (\d+\.\d+)[ \t]+[—–-][ \t]*([^\n]+)\n(.*?)(?=^#{2,3} (?:\S+ \d+\.\d+|Compact types and principal series)|\Z)",doc):
            sections[m[2]] = (m[1], m[3], sorted(set(re.findall(r"\[\[lean:([^\]|]+)",m[4]))))
    return sections

def header(mask, start):
    # The assignment at binder depth zero terminates the written statement.
    depth = 0
    assignments_in_lets = 0
    for m in re.finditer(r"«[^»]*»|\"(?:\\.|[^\"\\])*\"|:=|\b(?:where|letI?|haveI?|let_fun)\b|[([{⦃⟨⦄⟩)\]}]", mask[start:]):
        token = m.group()
        if depth == 0 and token in ("let","letI","have","haveI","let_fun"):
            assignments_in_lets += 1
        if depth == 0 and token == ":=" and assignments_in_lets:
            assignments_in_lets -= 1
            continue
        if depth == 0 and token in (":=", "where"):
            return start+m.start()
        if token in ("(", "[", "{", "⦃", "⟨"):
            depth += 1
        elif token in (")", "]", "}", "⦄", "⟩"):
            depth -= 1
    return None

def main():
    graph = json.loads(frozen(PAPER+"lean-dependencies.json"))
    paper = json.loads(frozen(PAPER+"status.json"))
    admissions = json.loads(frozen(PAPER+"admissions.json"))
    sections = paper_catalogue()
    if set(sections) != set(paper):
        raise ValueError(f"Unmatched paper headings: {set(paper) ^ set(sections)}")
    owners = defaultdict(set)
    for key, names in graph["witnesses"].items():
        for name in names:
            owners[name].add(key)
    for result, (_, _, names) in sections.items():
        for name in names:
            owners[name].add(result)
    need = {n.split(".")[-1] for n in owners}
    by_leaf = defaultdict(list)
    sources, masks = {}, {}
    for path, data in blobs():
        if not path.startswith("lean/") or path.startswith("lean/vendor/"):
            continue
        source = source_text(data)
        masked = mask_comments(source)
        for m in DECL.finditer(masked):
            leaf = m[2].split(".")[-1]
            if leaf in need:
                sources[path], masks[path] = data, masked
                by_leaf[leaf].append((path,m))
    records, issues = {}, {}
    for name in sorted(owners):
        candidates = by_leaf[name.split(".")[-1]]
        recorded = graph["lean_files"].get(name)
        if recorded:
            candidates = [(p,m) for p,m in candidates if p == recorded]
        if len(candidates) != 1:
            # For a qualified name, prefer a written qualified suffix or an exact local namespace.
            exact = [(p,m) for p,m in candidates if name.endswith("."+m[2]) and "." in m[2]]
            if len(exact) == 1:
                candidates = exact
        if len(candidates) != 1:
            issues[name] = sorted(set(p for p,_ in candidates))
            continue
        path,m = candidates[0]
        mask = masks[path]
        end = header(mask, m.end())
        if end is None:
            end = mask.find("\n",m.end())
        row = {"name":name, "reconstruction":name, "entries":sorted(owners[name]),
               "kind":m[1], "module":path[5:-5].replace("/", "."), "path":path,
               "line":1+mask.count("\n",0,m.start()),
               "header_sha256":hashlib.sha256(source_text(sources[path])[m.start():end].strip().encode()).hexdigest(),
               "module_sha256":hashlib.sha256(sources[path]).hexdigest()}
        records[name] = row
    OUT.mkdir(exist_ok=True)
    save_json(OUT/"declarations.json", records)
    save_json(OUT/"unresolved-citations.json", issues)
    archive = OUT/"statement-sources.zip"
    with ZipFile(archive, "w") as out:
        for path in sorted({row["path"] for row in records.values()}):
            info = ZipInfo(path, (1980,1,1,0,0,0))
            info.compress_type = ZIP_DEFLATED
            out.writestr(info, sources[path])
    entries = {n:{**assessment, "kind":sections[n][0], "title":sections[n][1],
                  "witnesses":graph["witnesses"][n], "text_citations":sections[n][2]}
               for n,assessment in paper.items()}
    save_json(OUT/"numbered-entries.json", entries)
    # Preserve the difference between the paper prerequisite graph and Lean reference paths.
    succ_paper, succ_lean = defaultdict(set), defaultdict(set)
    for n, s in paper.items():
        for dep in s.get("depends_on",[]):
            succ_paper[dep if isinstance(dep,str) else dep["number"]].add(n)
    for e in graph["edges"]:
        if "arguments" in e or "value" in e:
            succ_lean[e["from"]].add(e["to"])
    def closure(initial, graph):
        seen, todo = set(initial), list(initial)
        while todo:
            for next_node in graph[todo.pop()] - seen:
                seen.add(next_node)
                todo.append(next_node)
        return sorted(seen)
    for a in admissions:
        key = a["id"]
        direct = {n for n,s in paper.items() if key in s.get("admissions", [])}
        a["direct_paper_uses"] = sorted(direct)
        a["paper_uses_via_prerequisites"] = closure(direct,succ_paper)
        a["direct_archived_proof_or_argument_edges"] = sorted(succ_lean[key])
        a["archived_proof_or_argument_reachability"] = closure(succ_lean[key],succ_lean)
    save_json(OUT/"admission-uses.json", admissions)
    print(len(entries),"numbered entries;",len(records),"declarations;",len(issues),"unresolved citations")
    print(json.dumps(issues,ensure_ascii=False)[:3000])

if __name__ == "__main__":
    main()
