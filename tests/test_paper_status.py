"""Numbered statements must not inherit completion from a proved special case."""

import json
from pathlib import Path

import pytest

from scripts.paper_status import read_paper_results
from scripts import update_progress


def fixture_sources(tmp_path, *, coverage="partial", kind="Proposition"):
    knowledge = tmp_path / "docs" / "knowledge"
    paper = knowledge / "paper"
    paper.mkdir(parents=True)
    (paper / "02.md").write_text(f"# 2. Abelian covers\n\n## {kind} 2.2 — Central characters\n",
                               encoding="utf-8")
    assessment = {"2.2": {"coverage": coverage, "nodes": ["finite_case"],
                          "note": "Only the finite-group case is verified."}}
    (paper / "status.json").write_text(json.dumps(assessment), encoding="utf-8")
    entries = {"unitary_shimura.finite_case": {
        "id": "unitary_shimura.finite_case", "status": "proved",
        "declarations": ["FiniteCase.theorem"]}}
    return knowledge, entries


def test_proved_special_case_does_not_complete_the_paper_result(tmp_path):
    knowledge, entries = fixture_sources(tmp_path)
    result, = read_paper_results(knowledge, entries)
    assert result["status"] == "partial"
    assert "finite-group case" in result["note"]


def test_definition_is_distinguished_from_a_theorem(tmp_path):
    knowledge, entries = fixture_sources(tmp_path, coverage="complete", kind="Definition")
    entries["unitary_shimura.finite_case"]["status"] = "formalized"
    assert read_paper_results(knowledge, entries)[0]["status"] == "formalized"


@pytest.mark.parametrize("record_status, refs", [
    ("staged", [{"status": "resolved", "has_sorry": False}]),
    ("proved", [{"status": "resolved", "has_sorry": True}]),
    ("proved", [{"status": "unresolved", "has_sorry": False}]),
    ("proved", []),
])
def test_incomplete_evidence_never_receives_a_complete_badge(tmp_path, record_status, refs):
    knowledge, entries = fixture_sources(tmp_path, coverage="complete")
    entries["unitary_shimura.finite_case"].update(status=record_status, lean_refs=refs)
    result, = read_paper_results(knowledge, entries)
    assert result["status"] == "not-formalized"
    assert "do not currently certify completion" in result["note"]


def test_missing_assessment_and_missing_evidence_are_rejected(tmp_path):
    knowledge, entries = fixture_sources(tmp_path)
    with pytest.raises(ValueError, match="Missing paper evidence"):
        read_paper_results(knowledge, {})
    (knowledge / "paper/status.json").write_text("{}")
    with pytest.raises(ValueError, match="Missing paper status"):
        read_paper_results(knowledge, entries)


def test_conjecture_is_never_reported_as_proved(tmp_path):
    knowledge, entries = fixture_sources(tmp_path, coverage="conjecture", kind="Conjecture")
    assert read_paper_results(knowledge, entries)[0]["status"] == "conjecture"


def test_offline_progress_shares_numbered_statuses_without_javascript(tmp_path):
    knowledge, _ = fixture_sources(tmp_path)
    folder = knowledge / "nodes" / update_progress.TOPIC / "02_covers"
    folder.mkdir(parents=True)
    (folder / "finite_case.md").write_text(
        '---\nid: unitary_shimura.finite_case\ntitle: Finite case\nstatus: proved\n'
        'lean:\n  declarations: [FiniteCase.theorem]\n---\n\nA statement.\n', encoding="utf-8")
    page = update_progress.render_page(tmp_path, tmp_path / "progress.html", {},
                                       updated="2026-11-11T18:00+08:00")
    static = page.split("<script>", 1)[0]
    assert 'data-paper-result="2.2" data-paper-status="partial"' in static
    assert 'Only the finite-group case is verified.' in static
    assert 'href="docs/knowledge/paper/02.md"' in static
    assert 'These totals count supporting mathematical entries.' in static


def test_repository_covers_every_numbered_result_and_keeps_section_four_together():
    root = Path(__file__).resolve().parents[1]
    entries, _, _ = update_progress.read_entries(root)
    results = read_paper_results(root / "docs/knowledge", {e["id"]: e for e in entries})
    assert len(results) == 61
    by_number = {r["number"]: r for r in results}
    assert by_number["2.2"]["status"] == "partial"
    assert by_number["3.8"]["status"] == "partial"
    assert by_number["6.3"]["status"] == "partial"
    assert by_number["13.24"]["status"] == "partial"
    for number in ("4.18", "4.19", "4.20"):
        assert by_number[number]["status"] == "proved"
        assert by_number[number]["source"].name == "04.md"
