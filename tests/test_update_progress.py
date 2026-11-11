from __future__ import annotations

from html.parser import HTMLParser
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
    page = progress.render_page(tmp_path, tmp_path / "saved" / "progress.html",
                                {"summary": "A precise summary", "checks": [], "events": []},
                                updated="2026-11-05T22:00+08:00")
    assert 'Pending theorem &amp; &lt;script&gt;alert(1)&lt;/script&gt;' in page
    assert 'Lean proof status' in page
    assert 'All supporting entries' not in page
    assert 'id="results"' not in page and 'id="filters"' not in page
    assert 'class="badge status-proved"' in page and 'class="badge status-staged"' in page
    assert '<script>' not in page
    assert '<a href="#staged">Staged theorems</a>' in page
    staged_index = page.split('<section id="staged">', 1)[1].split('</section>', 1)[0]
    assert '<details><summary>04 roots <span class="muted">(1)</span></summary>' in staged_index
    assert 'href="../docs/knowledge/staged/' in staged_index
    assert 'Pending theorem' in staged_index
    assert 'A &amp; B' not in staged_index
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
