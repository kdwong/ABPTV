"""Regressions for false subject cycles and the initial ABPTV graph view."""

from graphlib import TopologicalSorter
import json
from pathlib import Path
import shutil
import subprocess

import pytest

from scripts import blueprint_preview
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


@pytest.fixture
def statement_preview(tmp_path: Path, monkeypatch) -> Path:
    """A small viewer with navigation already prepared and raw statement details."""
    unrelated_adjustments = [
        blueprint_preview.MARKER, blueprint_preview.NAVIGATION_MARKER,
        blueprint_preview.LABEL_MARKER, blueprint_preview.ZOOM_MARKER,
        blueprint_preview.ZOOM_INIT_FIXED,
        *(fresh for _, fresh in blueprint_preview.DATA_FETCHES),
    ]
    viewer = '/*\n' + '\n'.join(unrelated_adjustments) + '\n*/\n' + '''
  function renderNodePayload(payload) {
    return `
        <article>
          <span class="thm-title">${escapeHtml(payload.title)}</span>
          <span class="thm-status thm-status-${escapeHtml(payload.status)}">${escapeHtml(payload.status)}</span>
          <div class="thm-content">${payload.body_html}</div>
          ${renderLeanRefs(payload.lean_refs)}
        </article>`;
  }
'''
    (tmp_path / 'graph.js').write_text(viewer, encoding='utf-8')
    catalogue = tmp_path / 'RepresentationTheory' / 'RealCoveringGroups' / 'index.html'
    catalogue.parent.mkdir(parents=True)
    catalogue.write_text('<section id="abptv-graph-link"></section>', encoding='utf-8')
    (tmp_path / 'index.html').write_text('<p>Index</p>', encoding='utf-8')
    for name in ('graph.html', 'dep_graph_document.html'):
        (tmp_path / name).write_text(
            '<script src="graph.js"></script>'
            '<button id="graph-zoom-in-button"></button>'
            '<p id="abptv-graph-description"></p>'
            '<script id="graph-config" type="application/json">'
            '{"maxExpandNodes": 10, "maxVisibleNodes": 10}</script>',
            encoding='utf-8',
        )
    subgraph = tmp_path / 'topic.json'
    subgraph.write_text('{}\n', encoding='utf-8')
    monkeypatch.setattr(blueprint_preview, 'statement_subgraph',
                        lambda site: (subgraph, '{}\n', 1))
    monkeypatch.setattr(blueprint_preview, 'prepare_paper_sections', lambda site: None)
    monkeypatch.setattr(blueprint_preview, 'prepare_proof_sections', lambda site: None)
    return tmp_path


@pytest.mark.parametrize('legacy_hidden_status', [False, True])
def test_graph_details_keep_status_badges_and_hide_only_completed_lean_details(
    statement_preview: Path, tmp_path: Path, legacy_hidden_status: bool,
) -> None:
    node = shutil.which('node')
    if node is None:
        pytest.skip('Node.js is needed to exercise graph statement details')
    site = statement_preview
    graph_path = site / 'graph.js'
    blueprint_preview.prepare_preview(site)
    if legacy_hidden_status:
        graph = graph_path.read_text(encoding='utf-8')
        assert graph.count('const status = `') == 1
        graph_path.write_text(
            graph.replace('const status = `', 'const status = completed ? "" : `'),
            encoding='utf-8',
        )
        blueprint_preview.prepare_preview(site)

    graph = graph_path.read_text(encoding='utf-8')
    statuses = ['proved', 'formalized', 'staged', 'admitted']
    # Execute the transformed renderer, rather than checking only its source text.
    program = '''
function escapeHtml(value) { return String(value); }
function renderLeanRefs(refs) { return `<aside class="lean-details">${refs.join(',')}</aside>`; }
''' + graph + '''
const statuses = JSON.parse(process.argv[2]);
console.log(JSON.stringify(statuses.map(status => renderNodePayload({
  status, title: 'Theorem', body_html: '<p>The mathematical assertion.</p>',
  lean_refs: ['Example.result'],
}))));
'''
    script = tmp_path / 'statement-details.cjs'
    script.write_text(program, encoding='utf-8')
    result = subprocess.run(
        [node, str(script), json.dumps(statuses)],
        check=True, text=True, capture_output=True,
    )
    for status, rendered in zip(statuses, json.loads(result.stdout), strict=True):
        badge = f'<span class="thm-status thm-status-{status}">{status}</span>'
        assert rendered.count(badge) == 1
        assert ('class="lean-details"' in rendered) == (status not in {'proved', 'formalized'})
        assert '<p>The mathematical assertion.</p>' in rendered

    outputs = [graph_path, site / 'graph.html', site / 'dep_graph_document.html']
    original_bytes = [path.read_bytes() for path in outputs]
    blueprint_preview.prepare_preview(site)
    assert [path.read_bytes() for path in outputs] == original_bytes
