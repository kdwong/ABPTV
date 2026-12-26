"""Inventory project Lean sources, comment-free lines and the default import closure."""
from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]
BASE = "c3863ce916cae85f3bc6f228628ff3afd87627e1"
RCG = "lean/LanglandsLean/RepresentationTheory/RealCoveringGroups"
NORMAL = re.compile(r'''/-|--|r(#+)"|"""|"|«|\'(?:\\(?:u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|.)|[^\\'\n])\'''')
BLOCK = re.compile(r"/-|-/")
STRING = re.compile(r'\\.|"', re.S)
IMPORT = re.compile(r"^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([^\s]+)", re.M)

def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)

def blobs(rev=BASE):
    """Yield the exact objects in the commit, or production files in the checkout."""
    if rev == "WORKTREE":
        names = git("ls-files", "-co", "--exclude-standard", "-z", "--", "*.lean")
        for name in sorted(set(names.decode().split("\0")) - {""}):
            path = ROOT / name
            if path.is_file():
                yield name, path.read_bytes()
        return
    entries = git("ls-tree", "-rz", rev).split(b"\0")
    objects = []
    for entry in entries:
        if entry.endswith(b".lean"):
            meta, path = entry.split(b"\t", 1)
            objects.append((path.decode(), meta.split()[2]))
    stream = io.BytesIO(subprocess.run(["git", "cat-file", "--batch"],
                                       input=b"\n".join(h for _, h in objects)+b"\n",
                                       stdout=subprocess.PIPE, check=True, cwd=ROOT).stdout)
    for path, sha in objects:
        header = stream.readline().split()
        assert header[0] == sha and header[1] == b"blob"
        yield path, stream.read(int(header[2]))
        assert stream.read(1) == b"\n"

def mask_comments(source):
    """Keep literal text and line boundaries. Mask nested and single-line comments."""
    pieces = []
    pos = start = 0
    while (token := NORMAL.search(source, pos)):
        marker = token.group()
        if marker in ("/-", "--"):
            if marker == "--":
                end = source.find("\n", token.end())
                pos = end if end >= 0 else len(source)
            else:
                pos, depth = token.end(), 1
                while depth:
                    item = BLOCK.search(source, pos)
                    if item is None:
                        raise ValueError("Unterminated Lean block comment")
                    depth += 1 if item.group() == "/-" else -1
                    pos = item.end()
            pieces.extend((source[start:token.start()],
                           re.sub(r"[^\n]+", lambda m: " " * len(m.group()), source[token.start():pos])))
            start = pos
        elif marker == '"':
            pos = token.end()
            while (quote := STRING.search(source, pos)):
                pos = quote.end()
                if quote.group() == '"':
                    break
        elif marker == '«' or marker == '"""' or token[1]:
            terminator = '»' if marker == '«' else ('"' + token[1] if token[1] else '"""')
            end = source.find(terminator, token.end())
            pos = len(source) if end < 0 else end + len(terminator)
        else:
            pos = token.end()
    pieces.append(source[start:])
    return "".join(pieces)

def source_text(raw):
    return raw.decode("utf-8-sig").replace("\r\n", "\n")

def category(path, original):
    if path.startswith(RCG + "/") or path == RCG + ".lean":
        return "ABPTV-library"
    if re.fullmatch(r"lean/[^/]+Audit\.lean", path):
        return "ABPTV-audit"
    if path.startswith("lean/vendor/"):
        return "vendor"
    if path == "lean/LanglandsLean.lean":
        return "mixed-import-root"
    if path.startswith("lean/LanglandsLean/"):
        return "shared-foundations" if path in original else "ABPTV-added"
    if path == "lean/lakefile.lean" or path.startswith(("scripts/", "reduction/")):
        return "verification-or-configuration"
    return "other-existing" if path in original else "ABPTV-added"

def inventory(rev):
    original = set(git("ls-tree", "-r", "--name-only", BASE).decode().splitlines())
    rows, graph = {}, {}
    for path, raw in blobs(rev):
        source = source_text(raw)
        masked = mask_comments(source)
        mod = path[5:-5].replace("/", ".") if path.startswith("lean/") else ""
        imports = IMPORT.findall(masked)
        if mod and not path.startswith("lean/vendor/"):
            graph[mod] = imports
        rows[path] = dict(path=path, module=mod, category=category(path, original),
                          physical=source.count("\n") + int(bool(source) and not source.endswith("\n")),
                          code=sum(bool(line.strip()) for line in masked.split("\n")),
                          sha256=hashlib.sha256(raw).hexdigest(), imports=imports)
    reached, pending, unresolved = set(), ["LanglandsLean"], {}
    while pending:
        mod = pending.pop()
        if mod not in reached:
            reached.add(mod)
            for dep in graph[mod]:
                if dep in graph:
                    pending.append(dep)
                elif dep.startswith("LanglandsLean."):
                    unresolved.setdefault(dep, []).append(mod)
    for row in rows.values():
        row["reachable"] = row["module"] in reached
    return rows, unresolved

def summarize(rows):
    result = {}
    for row in rows.values():
        cat = result.setdefault(row["category"], Counter())
        cat.update(files=1, physical=row["physical"], code=row["code"], reachable=int(row["reachable"]))
    return result

def harish_chandra_library(rows):
    """Count the independent library once, including shared files in other directories."""
    root = "LanglandsLean.RepresentationTheory.HarishChandra"
    project = {r["module"]: r for r in rows.values() if r["module"].startswith("LanglandsLean")}
    if root not in project:
        return None
    seen, external, pending = set(), set(), [root]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        if name not in project:
            external.add(name)
            continue
        seen.add(name)
        pending.extend(project[name]["imports"])
    return dict(files=len(seen), physical=sum(project[m]["physical"] for m in seen),
                code=sum(project[m]["code"] for m in seen), modules=sorted(seen),
                outside_imports=sorted(external))

def save_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2)+"\n", encoding="utf8")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("revision", help="Git revision or WORKTREE")
    p.add_argument("output", type=Path)
    args = p.parse_args()
    rows, missing = inventory(args.revision)
    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output/"modules.tsv").open("w", encoding="utf8", newline="") as out:
        fields = ["path","module","category","physical","code","reachable","sha256","imports"]
        writer = csv.DictWriter(out, fieldnames=fields, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for _, row in sorted(rows.items()):
            writer.writerow({**row, "imports":" ".join(row["imports"])})
    totals = summarize(rows)
    primary = {k: sum(v[k] for c, v in totals.items() if c.startswith("ABPTV-"))
               for k in ("files","physical","code","reachable")}
    save_json(args.output/"counts.json", dict(primary=primary, groups=totals,
                                              harish_chandra=harish_chandra_library(rows),
                                              unresolved_project_imports=missing))
    print(json.dumps(primary), "Missing project imports:", len(missing))

if __name__ == "__main__":
    main()
