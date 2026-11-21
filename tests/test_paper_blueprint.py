"""Paper proof citations resolve to actual sources, including auxiliary lemmas."""
import json
import os
from pathlib import Path
import sys

import pytest

from scripts.paper_blueprint import numbered_blueprint


def paper_with_auxiliary(tmp_path, proof="trivial", name="Example.auxiliary"):
    compiler = Path(os.environ.get("MDBLUEPRINT_ROOT",
                    Path(__file__).resolve().parents[2] / "tmp" / "mdblueprint"))
    sys.path.insert(0, str(compiler))
    knowledge = tmp_path / "docs" / "knowledge"
    paper = knowledge / "paper"
    paper.mkdir(parents=True)
    (paper / "02.md").write_text(
        f"# 2. Abelian covers\n\n## Proposition 2.2 — Central characters\n\n[[lean:{name}]]\n",
        encoding="utf-8")
    (paper / "status.json").write_text(json.dumps({
        "2.2": {"coverage": "partial", "nodes": ["finite_case"], "note": "A proved step."}}),
        encoding="utf-8")
    source = tmp_path / "lean" / "LanglandsLean" / "Auxiliary.lean"
    source.parent.mkdir(parents=True)
    source.write_text(f"namespace Example\ntheorem auxiliary : True := by {proof}\nend Example\n",
                      encoding="utf-8")
    entries = {"finite_case": {"id": "unitary_shimura.finite_case", "status": "proved",
        "title": "Finite case", "href": "finite_case.html", "lean_refs": []}}
    overview = tmp_path / "site" / "RepresentationTheory" / "RealCoveringGroups" / "index.html"
    return knowledge, overview, entries


def test_paper_can_cite_auxiliary_lemma_not_listed_in_node(tmp_path):
    knowledge, overview, entries = paper_with_auxiliary(tmp_path)
    _, pages = numbered_blueprint(knowledge, overview, entries, "graph.html")
    assert "lean_LanglandsLean.Auxiliary.html#L2" in pages[overview.with_name("abptv_02.html")][1]
    assert "theorem auxiliary" in pages[overview.with_name("lean_LanglandsLean.Auxiliary.html")][1]


@pytest.mark.parametrize("proof,name,message", [
    ("sorry", "Example.auxiliary", "lacks a complete proof"),
    ("trivial", "Example.missing", "Unknown Lean declaration"),
])
def test_paper_rejects_unfinished_or_missing_auxiliary(tmp_path, proof, name, message):
    knowledge, overview, entries = paper_with_auxiliary(tmp_path, proof, name)
    with pytest.raises(ValueError, match=message):
        numbered_blueprint(knowledge, overview, entries, "graph.html")


def test_supporting_catalogue_links_to_numbered_paper_page(tmp_path, monkeypatch):
    from scripts import paper_sections
    knowledge, overview, entries = paper_with_auxiliary(tmp_path)
    catalogue = knowledge / "nodes" / paper_sections.TOPIC
    prerequisites = catalogue / "00_prerequisites"
    prerequisites.mkdir(parents=True)
    (catalogue / "topics.md").write_text("# Supporting entries\n", encoding="utf-8")
    (prerequisites / "topics.md").write_text(
        "# Prerequisites\n\n[Numbered results](../../../paper/02.md)\n", encoding="utf-8")
    (catalogue / "finite_case.md").write_text(
        "---\nid: unitary_shimura.finite_case\n---\n", encoding="utf-8")
    overview.parent.mkdir(parents=True)
    overview.write_text("<html><head></head><body><main>Topic</main></body></html>", encoding="utf-8")
    payload = overview.parents[2] / "node_payloads" / "unitary_shimura_finite_case.json"
    payload.parent.mkdir()
    payload.write_text(json.dumps(entries["finite_case"]), encoding="utf-8")
    monkeypatch.setattr(paper_sections, "SECTION_FOUR_ALIASES", {})
    paper_sections.prepare_paper_sections(overview.parents[2], knowledge_root=knowledge)
    page = overview.with_name("paper_00_prerequisites.html").read_text(encoding="utf-8")
    assert 'href="abptv_02.html"' in page
    supporting = overview.with_name("supporting_results.html").read_text(encoding="utf-8")
    assert '<table class="paper-sections">' not in supporting
