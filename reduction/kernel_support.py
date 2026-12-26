"""Trace project declarations used by the assigned numbered results or by given roots."""
import argparse
import csv
import gzip
import json
from collections import defaultdict
from pathlib import Path

from freeze import DECL
from inventory import ROOT, harish_chandra_library, inventory, mask_comments, save_json


# Count direct references to these names, stopping at the library boundary.
MARKERS = {
    "smooth_group": ("LieGroup", "GroupLieAlgebra", "ChartedSpace", "ContMDiff",
                     "mfderiv", "IsManifold", "ModelWithCorners"),
    "topological_cover": ("IsCoveringMap", "IsLocalHomeomorph"),
    "algebraic_cover": ("RealCoveringGroup.AlgebraicDoubleCover",),
    "compactness": ("CompactSpace", "IsCompact"),
    "integration": ("intervalIntegral", "MeasureTheory.integral"),
    "haar": ("MeasureTheory.Measure.haar", "MeasureTheory.Measure.haarMeasure",
             "MeasureTheory.Measure.IsHaarMeasure"),
}


def dependencies(records, roots):
    seen = set()
    stack = list(roots)
    while stack:
        name = stack.pop()
        if name not in seen:
            seen.add(name)
            row = records[name]
            stack.extend(row["type"])
            stack.extend(row["value"] or [])
    return seen


def import_scope(owners):
    """Compare source imports with the term dependencies of the same witnesses."""
    files, missing = inventory("WORKTREE")
    if missing:
        raise ValueError(f"Unresolved imports in the current project: {missing}")
    project = {r["module"]: r for r in files.values() if r["module"].startswith("LanglandsLean")}
    if not owners <= project.keys():
        raise ValueError(f"Witnesses from a different source tree: {owners - project.keys()}")
    included, pending = set(), list(owners)
    while pending:
        mod = pending.pop()
        if mod in project and mod not in included:
            included.add(mod)
            pending.extend(project[mod]["imports"])
    catalogues = {"LanglandsLean", "LanglandsLean.RepresentationTheory.RealCoveringGroups",
                  "LanglandsLean.RepresentationTheory.HarishChandra"}
    remaining = project.keys() - included - catalogues
    library = harish_chandra_library(files)
    general = set(library["modules"]) if library else set()
    abptv = {m for m in remaining - general if project[m]["category"] == "ABPTV-library"}

    def outside(modules):
        counts = {}
        for name in sorted(modules):
            row = project[name]
            source = mask_comments((ROOT / row["path"]).read_text(encoding="utf-8-sig"))
            proofs = [d[2] for d in DECL.finditer(source) if d[1] in ("lemma", "theorem")]
            counts[name] = dict(lines=row["physical"], names=proofs)
        return dict(files=len(counts), physical=sum(x["lines"] for x in counts.values()),
                    lemmas_and_theorems=sum(len(x["names"]) for x in counts.values()), modules=counts)

    return dict(witness_files=len(owners), including_imports=len(included),
                excluded_catalogues=sorted(catalogues & project.keys()),
                outside_abptv=outside(abptv), outside_general_library=outside(remaining & general),
                outside_other=outside(remaining - abptv - general))


def numbered(records):
    source = ROOT / "docs/knowledge/paper/lean-dependency-sources.json"
    groups = json.loads(source.read_text(encoding="utf8"))["numbered"]
    by_leaf = defaultdict(list)
    for name in records:
        by_leaf[name.rsplit(".", 1)[-1]].append(name)

    def resolve(n):
        if n in records:
            return n
        [name] = by_leaf[n]
        return name

    def describe(seen):
        external = {n for key in seen for n in records[key]["external"]}
        return dict(declarations=len(seen), modules=len({records[n]["module"] for n in seen}),
                    project_axioms=sorted(n for n in seen if records[n]["axiom"]),
                    sorry=sorted(n for n in seen if records[n]["sorry"]),
                    references=[k for k, names in MARKERS.items() if external.intersection(names)])

    union, owners = set(), set()
    details = {}
    for number, names in groups.items():
        if names:
            witnesses = list(map(resolve, names))
            owners.update(records[n]["module"] for n in witnesses)
            seen = dependencies(records, witnesses)
            union.update(seen)
            details[number] = describe(seen)
    return dict(markers=MARKERS, assigned=details, unassigned=[n for n in groups if not groups[n]],
                union=describe(union), project=describe(records), imports=import_scope(owners))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="Output of LeanProofDependencies.lean")
    parser.add_argument("output", type=Path)
    parser.add_argument("roots", nargs="*", help="Named roots for the historical module count")
    args = parser.parse_args()
    with args.export.open(encoding="utf8") as source:
        records = {r["name"]: r for r in map(json.loads, source)}
    args.output.mkdir(parents=True, exist_ok=True)
    if not args.roots:
        data = numbered(records)
        save_json(args.output / "numbered-support.json", data)
        print(len(data["assigned"]), "assigned results", data["union"])
        return

    with (ROOT / "reduction/baseline/modules.tsv").open(encoding="utf8") as f:
        counts = {r["module"]: int(r["physical"]) for r in csv.DictReader(f, delimiter="\t")
                  if r["category"] == "ABPTV-library"}
    results = {}
    union = set()
    for n in args.roots:
        root = "Langlands.RealCoveringGroups." + n
        seen = dependencies(records, [root])
        union.update(seen)
        mods = sorted({records[m]["module"] for m in seen})
        results[n] = dict(declarations=len(seen), modules=len(mods),
                          module_lines=sum(counts.get(k, 0) for k in mods), module_names=mods,
                          used_named_parameters=records[root]["used_parameters"],
                          direct_sorry_sites=sorted(m for m in seen if records[m]["sorry"]))
    ms = {records[m]["module"] for m in union}
    data = dict(roots=results, union=dict(declarations=len(union), modules=len(ms),
                                         module_lines=sum(counts.get(k, 0) for k in ms)),
                imported=dict(declarations=len(records), modules=len({r["module"] for r in records.values()})))
    save_json(args.output / "support.json", data)
    (args.output / "original-reference-graph.jsonl.gz").write_bytes(gzip.compress(args.export.read_bytes(), mtime=0))
    print({n: (v["declarations"], v["modules"], v["module_lines"]) for n, v in results.items()}, data["union"])


if __name__ == "__main__":
    main()
