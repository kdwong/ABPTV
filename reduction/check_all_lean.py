"""Check every ABPTV Lean source, including files outside the ordinary default target."""
import argparse
import csv
import hashlib
import json
import subprocess
from pathlib import Path

from inventory import ROOT, inventory, save_json
from verify_fpp import ARCHIVED, MANIFEST, check as check_fpp


def project_sources(edition):
    if edition == "current":
        rows, missing = inventory("WORKTREE")
        if missing:
            raise ValueError(f"Unresolved project imports: {missing}")
        return {row["module"]: {**row, "imports": " ".join(row["imports"])}
                for row in rows.values() if row["module"] and row["category"] != "vendor"}
    path = ROOT / "reduction" / edition / "modules.tsv"
    with path.open(encoding="utf8", newline="") as stream:
        return {row["module"]: row for row in csv.DictReader(stream, delimiter="\t")
                if row["module"] and row["category"] != "vendor"}


def closure(names, graph):
    result = set()
    pending = list(names)
    while pending:
        name = pending.pop()
        if name not in graph or name in result:
            continue
        result.add(name)
        pending.extend(graph[name]["imports"].split())
    return result


def plan(edition):
    graph = project_sources(edition)
    primary = {n for n, row in graph.items() if row["category"].startswith("ABPTV-")}
    if edition == "current":
        sources = check_fpp().keys() - ARCHIVED
    else:
        sources = json.loads(MANIFEST.read_text(encoding="utf8"))["sha256"]
    protected = {p.removeprefix("lean/").removesuffix(".lean").replace("/", ".") for p in sources}
    assert (primary | protected) <= graph.keys()
    project_library = {n for n in graph if n.startswith("LanglandsLean.")}
    ordinary = closure(["LanglandsLean"], graph)
    outside = (primary | protected | project_library) - ordinary
    # Top-level audit files are checked with Lean itself. Lake owns all
    # names in the LanglandsLean library and supplies the ordinary import paths.
    direct = {n for n in outside if not n.startswith("LanglandsLean.")}
    imports_of_direct = closure(direct, graph) - direct
    library = {n for n in outside | (imports_of_direct - ordinary) if n.startswith("LanglandsLean.")}
    implied = set()
    for name in library:
        implied.update(closure(graph[name]["imports"].split(), graph))
    extra_targets = sorted(library - implied)
    assert (primary | protected | project_library) <= ordinary | closure(extra_targets, graph) | direct
    return graph, {
        "edition": edition,
        "abptv_specific_sources": len(primary),
        "all_project_library_sources": len(project_library),
        "abptv_sources_in_default_target": len(primary & ordinary),
        "abptv_sources_outside_default_target": len(primary - ordinary),
        "spherical_fpp_sources": len(protected),
        "spherical_fpp_sources_outside_default_target": sorted(protected - ordinary),
        "additional_lake_targets": extra_targets,
        "separate_audit_files": [graph[n]["path"].removeprefix("lean/") for n in sorted(direct)],
    }


def check(root, command, log):
    with log.open("wb") as stream:
        run = subprocess.run(command, cwd=root, stdout=stream, stderr=subprocess.STDOUT)
    return {"command": command, "exit_code": run.returncode,
            "log": log.name, "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edition", choices=["baseline", "current"])
    parser.add_argument("package", type=Path)
    parser.add_argument("output", type=Path, help="Directory for the command logs and results")
    parser.add_argument("--plan-only", action="store_true")
    args = parser.parse_args()
    graph, record = plan(args.edition)
    package = args.package.resolve()
    output = args.output.resolve()
    output.mkdir(exist_ok=True, parents=True)
    save_json(output / "scope.json", record)
    if args.plan_only:
        print(json.dumps(record, indent=2))
        return
    if not (package / "lakefile.lean").is_file():
        raise ValueError(f"Missing package configuration in {package}")
    targets = record["additional_lake_targets"]
    assert all((package / graph[n]["path"].removeprefix("lean/")).is_file() for n in targets)
    results = []
    if targets:
        results.append(check(package, ["lake", "build", *targets], output / "additional-modules.log"))
    for audit in record["separate_audit_files"]:
        if not (package / audit).is_file():
            raise ValueError(f"Missing audit source {audit}")
        results.append(check(package, ["lake", "env", "lean", audit], output / (Path(audit).stem + ".log")))
    passed = all(r["exit_code"] == 0 for r in results)
    save_json(output / "results.json", {"passed": passed, "checks": results})
    print(f"Checked {len(targets)} additional Lake targets and {len(record['separate_audit_files'])} individual files.")
    raise SystemExit(0 if passed else 1)


if __name__ == "__main__":
    main()
