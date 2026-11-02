"""Regressions for false subject cycles and the initial ABPTV graph view."""

from graphlib import TopologicalSorter
import json
from pathlib import Path
import shutil
import subprocess

import pytest

from scripts.blueprint_preview import GRAPH_REPLACEMENT, TOPIC, statement_subgraph


def test_external_statements_do_not_become_a_circular_subject_box(tmp_path: Path) -> None:
    # A -> B -> C is acyclic, but identifying external A and C makes X <-> B.
    nodes = [
        {"id": name, "title": name, "kind": "theorem", "status": "proved"}
        for name in ("outside.a", "abptv.b", "outside.c", "unrelated.d")
    ]
    edges = [{"from": "outside.a", "to": "abptv.b"},
             {"from": "abptv.b", "to": "outside.c"}]
    (tmp_path / "graph.json").write_text(json.dumps({"nodes": nodes, "edges": edges}))
    payloads = tmp_path / "node_payloads"
    payloads.mkdir()
    for node in nodes:
        (payloads / f"{node['id'].replace('.', '_')}.json").write_text(
            json.dumps({"href": f"{node['id']}.html"}))
    path = tmp_path / "subgraphs" / "topics" / f"{TOPIC}.json"
    path.parent.mkdir(parents=True)
    path.write_text(json.dumps({
        "nodes": [nodes[1]], "edges": [], "counts": {"internal_nodes": 1},
        "boundary_topics": [{"id": "Outside"}],
        "boundary_edges": [{"from": "topic:Outside", "to": "abptv.b"},
                           {"from": "abptv.b", "to": "topic:Outside"}],
    }))

    _, contents, count = statement_subgraph(tmp_path)
    graph = json.loads(contents)
    assert count == 3
    assert {node["id"] for node in graph["nodes"]} == {"outside.a", "abptv.b", "outside.c"}
    assert graph["boundary_topics"] == graph["boundary_edges"] == []
    assert graph["counts"]["internal_nodes"] == 1
    assert graph["counts"]["external_nodes"] == 2
    assert [(e["from"], e["to"]) for e in graph["edges"]] == [
        (e["from"], e["to"]) for e in edges]
    predecessors = {node["id"]: set() for node in graph["nodes"]}
    for edge in graph["edges"]:
        predecessors[edge["to"]].add(edge["from"])
    assert list(TopologicalSorter(predecessors).static_order()) == [
        "outside.a", "abptv.b", "outside.c"]

    path.write_text(contents, encoding="utf-8")
    assert statement_subgraph(tmp_path)[1:] == (contents, count)


@pytest.mark.parametrize(("search", "hash_value", "expected"), [
    ("", "", [TOPIC]),
    ("?topic=AlgebraicGroups.Tori", "", ["AlgebraicGroups.Tori"]),
    ("", "#topic:AlgebraicGroups.Tori", ["AlgebraicGroups.Tori"]),
    ("?view=subjects", "", ["subjects"]),
    ("?view=subjects&topic=AlgebraicGroups.Tori", "", ["AlgebraicGroups.Tori"]),
    ("", "#unitary_shimura.root_rotation_structure", [TOPIC, "unitary_shimura.root_rotation_structure"]),
])
def test_initial_view_obeys_links_and_defaults_to_abptv(
    tmp_path: Path, search: str, hash_value: str, expected: list[str],
) -> None:
    node = shutil.which("node")
    if node is None:
        pytest.skip("Node.js is needed to exercise graph navigation")
    # Exercise the actual inserted JavaScript, with only drawing and fetching
    # replaced by observations; no browser or network is required.
    body = GRAPH_REPLACEMENT.removesuffix("\n  }\n\n  async function fetchTopicSubgraph")
    program = """
const calls = [];
const window = {location: JSON.parse(process.argv[2])};
const data = {};
async function fetchTopicSubgraph(topic) { calls.push(topic); return {topic}; }
function renderExpandedTopic() {}
function topicOverviewToDot() { calls.push('subjects'); }
function renderDot() {}
async function showNodeDetail(id) { calls.push(id); }
async function openGraph() {
""" + body + "\n}\nopenGraph().then(() => console.log(JSON.stringify(calls)));\n"
    script = tmp_path / "navigation.cjs"
    script.write_text(program, encoding="utf-8")
    result = subprocess.run(
        [node, str(script), json.dumps({"search": search, "hash": hash_value})],
        check=True, text=True, capture_output=True,
    )
    assert json.loads(result.stdout) == expected
