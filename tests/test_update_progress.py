from __future__ import annotations

from html.parser import HTMLParser
import json
from pathlib import Path

import pytest

from scripts import update_progress as progress


def _entry(root: Path, *, identity: str, title: str, status: str,
           section: str = "04_roots", area: str = "nodes") -> Path:
    folder = root / "docs" / "knowledge" / area / progress.TOPIC / section
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / (identity.replace(".", "_") + ".md")
    path.write_text(f'---\nid: {identity}\ntitle: "{title}"\nstatus: {status}\n---\n'
                    '\nThe mathematical statement.\n', encoding="utf-8")
    return path


def test_statuses_are_read_from_current_sources_in_both_locations(tmp_path: Path) -> None:
    first = _entry(tmp_path, identity="example.first", title="First assertion", status="proved")
    _entry(tmp_path, identity="example.second", title="Second assertion", status="staged",
           area="staged")
    entries, _, digest = progress.read_entries(tmp_path)
    assert {item["id"]: item["status"] for item in entries} == {
        "example.first": "proved", "example.second": "staged"}
    first.write_text(first.read_text().replace("status: proved", "status: formalized"))
    updated, _, updated_digest = progress.read_entries(tmp_path)
    assert updated[0]["status"] == "formalized"
    assert updated_digest != digest


def test_duplicate_identity_and_missing_status_are_rejected(tmp_path: Path) -> None:
    _entry(tmp_path, identity="example.first", title="First", status="proved")
    duplicate = _entry(tmp_path, identity="example.first", title="Second", status="staged",
                       area="staged")
    with pytest.raises(ValueError, match="Duplicate mathematical identity"):
        progress.read_entries(tmp_path)
    duplicate.write_text(duplicate.read_text().replace("example.first", "example.second")
                         .replace("status: staged\n", ""))
    with pytest.raises(ValueError, match="Missing status"):
        progress.read_entries(tmp_path)


def test_page_is_complete_without_scripts_and_has_no_network_dependencies(tmp_path: Path) -> None:
    _entry(tmp_path, identity="example.first", title="A & B <script>alert(1)</script>",
           status="proved")
    _entry(tmp_path, identity="example.second", title="Pending theorem & <script>alert(1)</script>", status="staged",
           area="staged")
    paper = tmp_path / "docs/knowledge/paper"
    paper.mkdir()
    (paper / "04.md").write_text("# 4. Roots\n\n## Lemma 4.1 — Root assertion\n", encoding="utf-8")
    (paper / "status.json").write_text(json.dumps({"4.1": {
        "coverage": "partial", "nodes": ["example.first", "example.second"],
        "note": "The full assertion remains incomplete.", "depends_on": []}}), encoding="utf-8")
    page = progress.render_page(tmp_path, tmp_path / "saved" / "progress.html",
                                {"summary": "A precise summary", "checks": [], "events": []},
                                updated="2026-11-05T22:00+08:00")
    assert 'Pending theorem &amp; &lt;script&gt;alert(1)&lt;/script&gt;' in page
    assert 'Scope and formal sources' in page
    assert 'A precise summary' not in page
    assert '<table' not in page
    assert 'id="sections"' not in page and 'id="staged"' not in page
    assert '<script>' not in page
    assert 'href="../docs/knowledge/staged/' in page
    assert 'A &amp; B &lt;script&gt;' in page
    assert 'href="../docs/knowledge/' in page
    assert 'fetch(' not in page
    assert '<link ' not in page
    assert '2026-11-05T22:00+08:00' in page

    class Resources(HTMLParser):
        def handle_starttag(self, tag, attrs):
            attributes = dict(attrs)
            assert not (tag == "script" and "src" in attributes)
            for attribute in ("src", "href"):
                assert not attributes.get(attribute, "").startswith(("http:", "https:", "//"))

    parser = Resources()
    parser.feed(page)
    parser.close()


def test_section_aliases_are_combined_and_expository_topics_are_not_assertions(tmp_path):
    _entry(tmp_path, identity="example.first", title="First", status="proved", section="03_root_lattices")
    _entry(tmp_path, identity="example.second", title="Second", status="proved", section="03_covering_cartan")
    guide = _entry(tmp_path, identity="example.guide", title="Reading guide", status="admitted",
                   section="03_covering_cartan")
    guide.write_text(guide.read_text().replace("status: admitted", "kind: topic\nstatus: admitted"))
    entries, _, _ = progress.read_entries(tmp_path)
    assert {entry["section"] for entry in entries} == {"3"}
    page = progress.render_page(tmp_path, tmp_path / "progress.html", {}, updated="2026-11-12")
    assert sum(entry.get("kind") != "topic" for entry in entries) == 2
    assert '<table' not in page
    assert 'Reading guide' not in page


def test_milestones_and_paper_index_precede_optional_verification(tmp_path):
    page = progress.render_page(tmp_path, tmp_path / "progress.html", {
        "summary": "Present position must not be shown",
        "milestones": [{"id": "M0", "title": "One project", "complete": True}],
        "assessment": {"counting": [{"title": "What the former table counted", "description": "Obsolete"}]},
    }, updated="2026-11-12")
    assert page.index('id="milestones"') < page.index('id="paper-results"') < page.index('id="verification"')
    assert 'Present position' not in page
    assert 'What the former table counted' not in page
