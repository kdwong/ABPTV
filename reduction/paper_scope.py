"""Find the Lean source required by all preserved paper declarations and registered proof obligations."""
import csv
import json
from collections import Counter, defaultdict
from pathlib import Path

from inventory import ROOT, RCG, save_json

PREFIX = "LanglandsLean.RepresentationTheory.RealCoveringGroups"
UMBRELLAS = {"LanglandsLean", PREFIX}


def closure(graph, roots):
    seen = set()
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name not in seen and name in graph:
            seen.add(name)
            todo.extend(graph[name]["imports"])
    return seen


def main():
    out = ROOT / "reduction"
    with (out / "baseline/modules.tsv").open(encoding="utf8", newline="") as handle:
        modules = {}
        for row in csv.DictReader(handle, delimiter="\t"):
            row["imports"] = row["imports"].split()
            row["physical"] = int(row["physical"])
            modules[row["module"]] = row
    by_path = {m["path"]: n for n, m in modules.items()}
    statements = json.loads((out / "baseline/declarations.json").read_text(encoding="utf8"))
    obligations = json.loads((out / "baseline/proof-obligations.json").read_text(encoding="utf8"))
    roots = {r["module"] for r in statements.values()} | {by_path[r["path"]] for r in obligations if r["path"] in by_path}
    reached = closure(modules, roots)
    primary = {n for n, r in modules.items() if r["category"].startswith("ABPTV")}
    extra = primary - reached - UMBRELLAS
    # Preserve the separate verification targets as well as all non-ABPTV mathematical developments.
    protected_external = {n for n, row in modules.items() if n not in UMBRELLAS and
                          (n not in primary or row["category"] == "ABPTV-audit")}
    external_closure = closure(modules, protected_external)
    removable = extra - external_closure
    references = defaultdict(set)
    for n,rec in modules.items():
        if n in UMBRELLAS:
            continue
        for dep in rec["imports"]:
            if dep in removable:
                references[dep].add(n)
    assert all(parents <= removable for parents in references.values())
    def summary(names):
        return dict(modules=len(names), physical_lines=sum(modules[n]["physical"] for n in names))
    info = dict(frozen_declarations=len(statements), registered_obligations=len(obligations),
                root_modules=sorted(roots), mathematical_paper_closure=summary(primary & reached),
                primary_outside_paper_closure=summary(extra),
                protected_by_other_targets=summary(extra & external_closure),
                outside_all_preserved_targets=summary(removable),
                reference_only=True, modules_outside_all_preserved_targets=[
                    dict(module=n, path=modules[n]["path"], physical_lines=modules[n]["physical"],
                         referenced_by=sorted(references[n])) for n in sorted(removable)])
    save_json(out / "baseline/paper-scope.json", info)
    for k,v in info.items():
        if isinstance(v,dict): print(k,v)
    print("Source files and written conclusions outside the paper closure are still present in this experiment.")


if __name__ == "__main__":
    main()
