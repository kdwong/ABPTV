"""Compare the ABPTV sources required by specific Harish–Chandra and theta results."""
import argparse
import csv
import json
from pathlib import Path

from inventory import IMPORT, ROOT, mask_comments, save_json

PREFIX = "LanglandsLean.RepresentationTheory.RealCoveringGroups."
HC_PREFIX = "LanglandsLean.RepresentationTheory.HarishChandra."
TARGETS = [
    "JointRepresentationClasses", "JointActionEquivalence", "ThetaUnitarity",
    "ThetaMetaplecticUnitarity", "Theorem14", "Theorem15",
    "SphericalJointSurjectiveComparison", "SphericalSubquotientEquivalence",
    "SphericalSubquotientReparametrization", "DistinguishedConstituentActions",
]


def modules(directory):
    with (directory / "modules.tsv").open(encoding="utf8", newline="") as handle:
        return {row["module"]: (row["imports"].split(), int(row["physical"]), row["category"])
                for row in csv.DictReader(handle, delimiter="\t")}


def closure(graph, root):
    seen = set()
    todo = [root]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(dep for dep in graph[name][0] if dep in graph and dep not in seen)
    return {name for name in seen if graph[name][2].startswith("ABPTV")}


def target_module(graph, target):
    """Resolve the same target in inventories before and after the subject reorganization."""
    if PREFIX + target in graph:
        return PREFIX + target
    matches = [name for name in graph if name.startswith(HC_PREFIX) and name.endswith("." + target)]
    if len(matches) != 1:
        raise ValueError(f"Expected one module for {target}, found {matches}")
    return matches[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--overlay", type=Path)
    args = parser.parse_args()
    before = modules(ROOT / "reduction/baseline")
    after = modules(ROOT / "reduction/current")
    if args.overlay:
        for file in args.overlay.rglob("*.lean"):
            name = ".".join(file.relative_to(args.overlay).with_suffix("").parts)
            src = file.read_text(encoding="utf-8-sig")
            after[name] = (IMPORT.findall(mask_comments(src)), len(src.splitlines()), "ABPTV-library")
    report = {}
    for target in TARGETS:
        original = closure(before, target_module(before, target))
        reconstructed = closure(after, target_module(after, target))
        entry = {
            "before_modules": len(original), "after_modules": len(reconstructed),
            "before_lines": sum(before[n][1] for n in original),
            "after_lines": sum(after[n][1] for n in reconstructed),
            "no_longer_required": sorted(original - reconstructed),
            "now_required": sorted(reconstructed - original),
            "current_prerequisites_including_target": sorted(reconstructed),
        }
        report[target] = entry
        print(f"{target}: {len(original)} -> {len(reconstructed)} modules, "
              f"{entry['before_lines']} -> {entry['after_lines']} physical lines")
    save_json(args.output, report)


if __name__ == "__main__":
    main()
