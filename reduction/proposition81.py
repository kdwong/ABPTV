"""Count Proposition 8.1 and its supporting modules from two complete Lean source inventories."""
import csv
import json

from freeze import DECL, header
from inventory import BASE, ROOT, git, mask_comments, save_json, source_text
from verify_fpp import check as protected_spherical_sources
from section8_support import check_support

REDUCTION = ROOT / "reduction"
COVERING = "LanglandsLean.RepresentationTheory.RealCoveringGroups."
RESULT = REDUCTION / "verification/proposition-8-1/counts.json"


def read_json(path):
    return json.loads(path.read_text(encoding="utf8"))


def module_name(path):
    return path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")


def module_counts(label):
    with (REDUCTION / label / "modules.tsv").open(encoding="utf8", newline="") as stream:
        return {row["module"]: row for row in csv.DictReader(stream, delimiter="\t") if row["module"]}


def local_imports(roots, modules):
    queue = list(roots)
    seen = set()
    while queue:
        name = queue.pop()
        if name in seen or name not in modules:
            continue
        seen.add(name)
        queue.extend(modules[name]["imports"].split())
    return {name for name in seen if modules[name]["category"] in ("ABPTV-library", "ABPTV-added")}


def proof_size(source, name):
    """Physical lines after the assignment to the named theorem, including its first proof line."""
    masked = mask_comments(source)
    decl, = [m for m in DECL.finditer(masked) if m[2] == name.rsplit(".", 1)[-1]]
    start = header(masked, decl.end())
    if start is None:
        raise ValueError(f"The end of the statement of {name} could not be identified.")
    # Both principal theorems are the final declarations in their respective namespaces.
    body = source[start:].split("\nend ", 1)[0].rstrip()
    return len(body.splitlines())


def measure():
    entries = read_json(REDUCTION / "baseline/numbered-entries.json")
    declarations = read_json(REDUCTION / "baseline/declarations.json")
    witnesses = entries["8.1"]["witnesses"]
    principal = {declarations[n]["module"] for n in witnesses}
    frozen_other = {d["module"] for d in declarations.values() if set(d["entries"]) - {"8.1"}}
    foundations = {COVERING + name for group in read_json(REDUCTION / "retained-foundations.json").values()
                   for name in group}
    fpp = {module_name(path) for path in protected_spherical_sources()}
    obligations = {module_name(row["path"]) for row in read_json(REDUCTION / "baseline/proof-obligations.json")}
    result = {"baseline_revision": BASE, "principal_declarations": witnesses, "protected_spherical_sources": len(fpp)}
    graphs = {label: module_counts(label) for label in ("baseline", "current")}
    precise = {}
    for label, graph in graphs.items():
        all_used = local_imports(principal, graph)
        reserved = local_imports(frozen_other | foundations | fpp | obligations, graph)
        scopes = {"principal_files": principal, "imports_including_shared_files": all_used,
                  "files_specific_to_8_1": all_used - reserved}
        precise[label] = scopes
        result[label] = {k: {"modules": len(v), "physical_lines": sum(int(graph[n]["physical"]) for n in v)}
                         for k, v in scopes.items()}
        principal_sources = {}
        for name in witnesses:
            path = declarations[name]["path"]
            src = source_text(git("show", BASE + ":" + path) if label == "baseline" else (ROOT / path).read_bytes())
            principal_sources[name] = {"file": path, "file_lines": len(src.splitlines()),
                                       "theorem_proof_lines": proof_size(src, name)}
        result[label]["principal_sources"] = principal_sources
    result["net_lines_in_import_scopes"] = {
        scope: result["baseline"][scope]["physical_lines"] - result["current"][scope]["physical_lines"]
        for scope in precise["current"]
    }
    def physical_lines(label, module):
        row = graphs[label].get(module)
        return int(row["physical"]) if row else 0

    # An omitted import can leave the whole source file in the edition.
    # Measure both editions on the same set of paths for actual source reductions.
    result["net_physical_lines_removed"] = {
        scope: sum(physical_lines("baseline", name) - physical_lines("current", name)
                   for name in precise["baseline"][scope] | precise["current"][scope])
        for scope in precise["current"]
    }
    before = precise["baseline"]["files_specific_to_8_1"]
    after = precise["current"]["files_specific_to_8_1"]
    changes = []
    for name in sorted(before | after):
        old = physical_lines("baseline", name)
        new = physical_lines("current", name)
        if old != new:
            changes.append({"module": name, "before": old, "after": new, "net_removed": old - new})
    result["specific_changes_by_file"] = changes
    result["scope_added"] = sorted(after - before)
    result["scope_removed"] = sorted(before - after)
    assert sum(row["net_removed"] for row in changes) == result["net_physical_lines_removed"]["files_specific_to_8_1"]
    result["documented_section_8_material"] = check_support(
        graphs, precise, result["net_physical_lines_removed"]["files_specific_to_8_1"]
    )
    return result


if __name__ == "__main__":
    report = measure()
    RESULT.parent.mkdir(parents=True, exist_ok=True)
    save_json(RESULT, report)
    print(json.dumps(report["net_physical_lines_removed"], indent=2))
    for name in report["principal_declarations"]:
        print(name, report["baseline"]["principal_sources"][name], report["current"]["principal_sources"][name])
