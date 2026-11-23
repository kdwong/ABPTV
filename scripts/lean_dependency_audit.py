"""Compare numbered paper prerequisites with Lean declaration references."""

import argparse
from collections import defaultdict, deque
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
PAPER = Path("docs/knowledge/paper")


def read_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def nearest_references(root: str, field: str, declarations: dict, owners: dict):
    """Find a shortest declaration chain to each first numbered or supporting result."""
    pending = deque([(root,)])
    visited = {root}
    while pending:
        chain = pending.popleft()
        for name in sorted(declarations[chain[-1]][field] or ()):
            if name in visited:
                continue
            visited.add(name)
            path = (*chain, name)
            if name in owners:
                if owners[name] != owners[root]:
                    yield owners[name], path
                # Each selected declaration is examined independently.
                continue
            pending.append(path)


def audit(declarations: dict, mapping: dict, paper: dict) -> dict:
    if set(mapping["numbered"]) != set(paper):
        raise ValueError("The declaration mapping must cover every numbered paper result.")
    modules = {row["module"] for row in declarations.values()}
    additional = mapping.get("additional_modules", [])
    if set(additional) - modules:
        raise ValueError("Some required additional Lean modules were absent from the export.")
    suffixes = defaultdict(list)
    for name in declarations:
        suffixes[name.rsplit(".", 1)[-1]].append(name)

    def resolve(name):
        matches = [name] if name in declarations else suffixes[name]
        if len(matches) != 1:
            raise ValueError(f"Expected one Lean declaration for {name}. Found {matches}.")
        return matches[0]

    supporting = mapping["supporting"]
    if set(supporting) & set(paper):
        raise ValueError("Supporting results must have distinct identifiers.")
    nodes = {**mapping["numbered"],
             **{key: value["declarations"] for key, value in supporting.items()}}
    nodes = {key: [resolve(name) for name in names] for key, names in nodes.items()}
    owners = {}
    for node, names in nodes.items():
        for name in names:
            if name in owners:
                raise ValueError(f"The declaration {name} belongs to two graph nodes.")
            if declarations[name]["sorry"] or declarations[name]["value"] is None:
                raise ValueError(f"No complete Lean value was exported for {name}.")
            owners[name] = node

    references = defaultdict(dict)
    for root, target in owners.items():
        for field, kind in [("value", "value"), ("type", "type")]:
            for source, path in nearest_references(root, field, declarations, owners):
                existing = references[source, target].get(kind)
                if existing is None or (len(path), path) < (len(existing), existing):
                    references[source, target][kind] = path

    for source, name, parameter in mapping["arguments"]:
        root = resolve(name)
        if source not in nodes or root not in owners:
            raise ValueError(f"Unknown source or target in explicit argument {source}, {name}.")
        if parameter not in (declarations[root]["used_parameters"] or ()):
            raise ValueError(f"The value of {root} does not use parameter {parameter}.")
        references[source, owners[root]].setdefault("arguments", []).append([root, parameter])

    graph_pairs = set(references)
    paper_pairs = {}
    for target, assessment in paper.items():
        for prerequisite in assessment.get("depends_on", []):
            if isinstance(prerequisite, str):
                paper_pairs[prerequisite, target] = ""
            else:
                paper_pairs[prerequisite["number"], target] = prerequisite.get("part", "")

    successors = defaultdict(set)
    for source, target in graph_pairs:
        successors[source].add(target)

    def has_path(source, target):
        pending = [source]
        visited = {source}
        while pending:
            current = pending.pop()
            if target in successors[current]:
                return True
            for next_node in successors[current] - visited:
                pending.append(next_node)
                visited.add(next_node)
        return False

    evidence_names = set(owners)
    for evidence in references.values():
        for kind in ("value", "type"):
            evidence_names.update(evidence.get(kind, ()))
    return {
        "scope": {
            "import_root": "LanglandsLean",
            "additional_modules": additional,
            "modules": len(modules),
            "declarations": len(declarations),
            "numbered_results": len(paper),
            "numbered_results_with_declarations": sum(bool(nodes[number]) for number in paper),
        },
        "witnesses": nodes,
        "supporting": {key: {field: value for field, value in record.items()
                             if field != "declarations"} for key, record in supporting.items()},
        "lean_files": {
            name: "lean/" + declarations[name]["module"].replace(".", "/") + ".lean"
            for name in sorted(evidence_names)
        },
        "edges": [
            {"from": source, "to": target, **references[source, target]}
            for source, target in sorted(graph_pairs)
        ],
        "comparison": {
            "paper_edges": len(paper_pairs),
            "retained_pairs": len(set(paper_pairs) & graph_pairs),
            "paper_only": [
                {"from": source, "to": target, "scope": paper_pairs[source, target],
                 "reachable_in_graph": has_path(source, target)}
                for source, target in sorted(set(paper_pairs) - graph_pairs)
            ],
            "lean_only_numbered": [
                {"from": source, "to": target}
                for source, target in sorted(graph_pairs - set(paper_pairs))
                if source in paper and target in paper
            ],
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("references", type=Path, help="JSON Lines exported by LeanProofDependencies.lean")
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    paper_dir = args.root / PAPER
    with args.references.open(encoding="utf-8") as source:
        declarations = {row["name"]: row for row in map(json.loads, source)}
    report = audit(declarations, read_json(paper_dir / "lean-dependency-sources.json"),
                   read_json(paper_dir / "status.json"))
    output = paper_dir / "lean-dependencies.json"
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Audited {report['scope']['declarations']:,} declarations. {len(report['edges'])} graph arrows.")
    comparison = report["comparison"]
    print(f"{comparison['retained_pairs']} paper pairs represented. "
          f"{len(comparison['paper_only'])} paper edges absent. "
          f"{len(comparison['lean_only_numbered'])} new numbered pairs.")


if __name__ == "__main__":
    main()
