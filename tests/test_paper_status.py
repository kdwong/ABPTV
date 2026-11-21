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
    assert 'Scope and formal sources' in static
    assert '<table' not in static


def test_repository_covers_every_numbered_result_and_keeps_section_four_together():
    root = Path(__file__).resolve().parents[1]
    entries, _, _ = update_progress.read_entries(root)
    results = read_paper_results(root / "docs/knowledge", {e["id"]: e for e in entries})
    assert len(results) == 61
    by_number = {r["number"]: r for r in results}
    assert by_number["2.2"]["status"] == "proved"
    assert by_number["3.8"]["status"] == "proved"
    assert by_number["6.3"]["status"] == "proved"
    assert by_number["13.24"]["status"] == "proved-with-admissions"
    for number in ("4.18", "4.19", "4.20"):
        assert by_number[number]["status"] == "proved"
        assert by_number[number]["source"].name == "04.md"


def test_accepted_paper_input_is_not_counted_as_proved(tmp_path):
    knowledge, entries = fixture_sources(tmp_path, coverage="paper-input")
    result, = read_paper_results(knowledge, entries)
    assert result["status"] == "paper-input"
    from scripts.paper_status import status_badge, status_counts
    assert "Accepted paper input (unproved)" in status_badge(result)
    assert "Proved in Lean" not in status_counts([result])


@pytest.mark.parametrize("coverage, expected", [
    ("complete", "proved-with-admissions"), ("partial", "partial"),
])
def test_admission_distinguishes_a_completed_proof_from_unfinished_work(tmp_path, coverage, expected):
    knowledge, entries = fixture_sources(tmp_path, coverage=coverage)
    (knowledge / "paper/admissions.json").write_text(json.dumps([
        {"id": "external", "title": "External theorem", "statement": "An admitted assertion."}
    ]))
    path = knowledge / "paper/status.json"
    record = json.loads(path.read_text())
    record["2.2"]["admissions"] = ["external"]
    path.write_text(json.dumps(record))
    result, = read_paper_results(knowledge, entries)
    assert result["status"] == expected
    entries["unitary_shimura.finite_case"].update(
        lean_refs=[{"status": "resolved", "has_sorry": True}])
    assert read_paper_results(knowledge, entries)[0]["status"] == "not-formalized"


def test_completed_conditional_part_does_not_complete_its_application(tmp_path):
    knowledge, entries = fixture_sources(tmp_path)
    (knowledge / "paper/admissions.json").write_text(json.dumps([
        {"id": "external", "title": "External theorem", "statement": "An admitted assertion."}
    ]))
    path = knowledge / "paper/status.json"
    record = json.loads(path.read_text())
    record["2.2"]["proved_parts"] = [{
        "name": "Conditional deduction", "nodes": ["finite_case"],
        "admissions": ["external"], "note": "The comparison hypothesis remains to be established."
    }]
    path.write_text(json.dumps(record))
    result, = read_paper_results(knowledge, entries)
    assert result["status"] == "partial"
    assert result["proved_parts"][0]["status"] == "proved-with-admissions"
    entries["unitary_shimura.finite_case"].update(
        lean_refs=[{"status": "resolved", "has_sorry": True}])
    with pytest.raises(ValueError, match="Incomplete evidence for proved part"):
        read_paper_results(knowledge, entries)


def test_repository_admissions_have_direct_uses_and_consistent_labels():
    from scripts.paper_status import read_admissions
    root = Path(__file__).resolve().parents[1]
    entries, _, _ = update_progress.read_entries(root)
    results = read_paper_results(root / "docs/knowledge", {e["id"]: e for e in entries})
    admissions = read_admissions(root / "docs/knowledge")
    by_number = {item["number"]: item for item in results}
    for number in ("8.1", "13.19", "13.21", "13.22", "13.24", "14.2"):
        assert by_number[number]["status"] == "proved-with-admissions"
    for number in ("12.1", "12.4", "12.7", "12.9"):
        assert by_number[number]["status"] == "proved-with-admissions"
        assert by_number[number]["admissions"] == ["13.23"]
    assert {"ab-induction", "li-results", "joint-harmonics", "przebinda"} <= admissions.keys()
    direct = {identity for item in results for identity in item["admissions"]}
    direct.update(identity for item in results for part in item["proved_parts"]
                  for identity in part["admissions"])
    assert direct == admissions.keys()
    page = update_progress.render_page(root, root / "progress.html", {}, updated="2026-11-20")
    for identity in admissions:
        assert f'id="admission-{identity}"' in page
        assert f'href="#admission-{identity}"' in page
    assert "Proved in Lean (with admitted result)" in page
    assert "The statuses record the local formalization." not in page


def test_paper_index_shows_a_numbered_statement_once_despite_multiple_supporting_entries(tmp_path):
    knowledge, _ = fixture_sources(tmp_path)
    folder = knowledge / "nodes" / update_progress.TOPIC / "02_covers"
    folder.mkdir(parents=True)
    for name in ["finite_case", "auxiliary_one", "auxiliary_two"]:
        (folder / f"{name}.md").write_text(
            f'---\nid: unitary_shimura.{name}\ntitle: {name}\nstatus: proved\n'
            'kind: lemma\nlean:\n  declarations: [FiniteCase.theorem]\n---\n', encoding="utf-8")
    page = update_progress.render_page(tmp_path, tmp_path / "progress.html", {}, updated="2026-11-12")
    assert page.count('data-paper-result="2.2"') == 1
    assert 'data-paper-status="partial"' in page
    assert 'id="paper-section-2"' in page
    assert '<table' not in page


def test_dependency_links_expose_an_unfinished_prerequisite(tmp_path):
    knowledge, _ = fixture_sources(tmp_path)
    with (knowledge / "paper/02.md").open("a", encoding="utf-8") as stream:
        stream.write("\n## Lemma 2.3 — Consequence\n")
    path = knowledge / "paper/status.json"
    record = json.loads(path.read_text())
    record["2.3"] = {"coverage": "none", "nodes": [], "note": "Unfinished.", "depends_on": ["2.2"]}
    path.write_text(json.dumps(record))
    folder = knowledge / "nodes" / update_progress.TOPIC / "02_covers"
    folder.mkdir(parents=True)
    (folder / "finite_case.md").write_text(
        '---\nid: unitary_shimura.finite_case\ntitle: Finite case\nstatus: proved\n'
        'lean:\n  declarations: [FiniteCase.theorem]\n---\n', encoding="utf-8")
    page = update_progress.render_page(tmp_path, tmp_path / "progress.html", {}, updated="2026-11-12")
    assert 'href="#paper-result-2-2"' in page
    assert 'Proposition 2.2 — partial' in page


def test_repository_dependencies_distinguish_prerequisites_from_applications():
    root = Path(__file__).resolve().parents[1]
    entries, _, _ = update_progress.read_entries(root)
    results = read_paper_results(root / "docs/knowledge", {entry["id"]: entry for entry in entries})
    assert all(item["dependencies_reviewed"] for item in results)
    deps = {item["number"]: {dep if isinstance(dep, str) else dep["number"]
                            for dep in item["dependencies"]} for item in results}
    assert "13.23" in deps["13.24"] and "13.24" not in deps["13.23"]
    assert not {"1.4", "1.5"} & deps["7.1"]
    assert "5.5" in deps["5.6"]
    assert deps["3.8"] == {"3.5"}
    assert "3.8" in deps["4.8"]
    detection_cases = {"12.1", "12.4", "12.7", "12.9"}
    assert all("13.23" in deps[number] for number in detection_cases)
    assert all(not {"13.10", "13.19"} & deps[number] for number in detection_cases)
    assert not detection_cases & deps["13.23"]
    def visit(number, active, done):
        assert number not in active, f"Circular mathematical prerequisites at {number}"
        if number not in done:
            for dependency in deps[number]:
                visit(dependency, active | {number}, done)
            done.add(number)
    done = set()
    for number in deps:
        visit(number, set(), done)


@pytest.mark.parametrize("source_section, target_kind, accepted", [
    (2, "Theorem", False),
    (2, "Definition", True),
    (1, "Theorem", True),
])
def test_later_section_references_distinguish_definitions_and_introductory_announcements(
        tmp_path, source_section, target_kind, accepted):
    paper = tmp_path / "paper"
    paper.mkdir()
    source = f"{source_section}.1"
    (paper / f"{source_section:02}.md").write_text(
        f"# {source_section}. Earlier section\n\n## Lemma {source} — Earlier assertion\n")
    (paper / "03.md").write_text(
        f"# 3. Later section\n\n## {target_kind} 3.1 — Later statement\n")
    (paper / "status.json").write_text(json.dumps({
        source: {"coverage": "none", "note": "Unfinished.", "depends_on": ["3.1"]},
        "3.1": {"coverage": "none", "note": "Unfinished.", "depends_on": []},
    }))
    if accepted:
        assert len(read_paper_results(tmp_path, {})) == 2
    else:
        with pytest.raises(ValueError, match="Later-section theorem prerequisite"):
            read_paper_results(tmp_path, {})


@pytest.mark.parametrize("reason, accepted", [("Explicitly admitted external theorem.", True),
                                               ("", False), (None, False)])
def test_later_prerequisite_requires_an_explicit_nonempty_order_justification(
        tmp_path, reason, accepted):
    paper = tmp_path / "paper"
    paper.mkdir()
    (paper / "12.md").write_text("# 12. Compact types\n\n## Lemma 12.1 — Detection\n")
    (paper / "13.md").write_text("# 13. Operators\n\n## Theorem 13.23 — External detection\n")
    (paper / "status.json").write_text(json.dumps({
        "12.1": {"coverage": "none", "note": "Comparison outstanding.", "depends_on": [
            {"number": "13.23", "order_justification": reason}]},
        "13.23": {"coverage": "paper-input", "note": "Admitted.", "depends_on": []},
    }))
    if accepted:
        earlier, later = read_paper_results(tmp_path, {})
        assert earlier["status"] == "not-formalized"
        assert later["status"] == "paper-input"
    else:
        with pytest.raises(ValueError, match="Missing dependency-order justification"):
            read_paper_results(tmp_path, {})


def test_order_justification_does_not_permit_circular_prerequisites(tmp_path):
    paper = tmp_path / "paper"
    paper.mkdir()
    (paper / "12.md").write_text("# 12. Compact types\n\n## Lemma 12.1 — Detection\n")
    (paper / "13.md").write_text("# 13. Operators\n\n## Theorem 13.23 — External detection\n")
    (paper / "status.json").write_text(json.dumps({
        "12.1": {"coverage": "none", "note": "Unfinished.", "depends_on": [
            {"number": "13.23", "order_justification": "Use the external theorem."}]},
        "13.23": {"coverage": "paper-input", "note": "Admitted.", "depends_on": ["12.1"]},
    }))
    with pytest.raises(ValueError, match="Circular paper prerequisites"):
        read_paper_results(tmp_path, {})


def test_circular_prerequisites_are_rejected(tmp_path):
    paper = tmp_path / "paper"
    paper.mkdir()
    (paper / "02.md").write_text(
        "# 2. Covers\n\n## Lemma 2.1 — First assertion\n\n## Lemma 2.2 — Second assertion\n")
    (paper / "status.json").write_text(json.dumps({
        "2.1": {"coverage": "none", "note": "Unfinished.", "depends_on": ["2.2"]},
        "2.2": {"coverage": "none", "note": "Unfinished.", "depends_on": ["2.1"]},
    }))
    with pytest.raises(ValueError, match="Circular paper prerequisites"):
        read_paper_results(tmp_path, {})


@pytest.mark.parametrize("definition_prerequisite, accepted", [("2.2", True), ("3.1", False)])
def test_forward_definition_preserves_the_order_of_its_theorem_prerequisites(
        tmp_path, definition_prerequisite, accepted):
    paper = tmp_path / "paper"
    paper.mkdir()
    (paper / "02.md").write_text(
        "# 2. Earlier section\n\n## Lemma 2.1 — Assertion\n\n## Lemma 2.2 — Foundation\n")
    (paper / "03.md").write_text(
        "# 3. Later section\n\n## Theorem 3.1 — Later theorem\n\n## Definition 3.2 — Terminology\n")
    records = {number: {"coverage": "none", "note": "Unfinished.", "depends_on": []}
               for number in ("2.1", "2.2", "3.1", "3.2")}
    records["2.1"]["depends_on"] = ["3.2"]
    records["3.2"]["depends_on"] = [definition_prerequisite]
    (paper / "status.json").write_text(json.dumps(records))
    if accepted:
        assert len(read_paper_results(tmp_path, {})) == 4
    else:
        with pytest.raises(ValueError, match=r"Later-section theorem prerequisite for 2\.1: 3\.1"):
            read_paper_results(tmp_path, {})
