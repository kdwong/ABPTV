from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys

import pytest

from scripts import refresh_blueprint as refresh


def _paths(tmp_path: Path) -> refresh.RefreshPaths:
    repository, tool = tmp_path / "repository", tmp_path / "mdblueprint"
    knowledge = repository / "docs" / "knowledge"
    knowledge.mkdir(parents=True)
    (knowledge / "mdblueprint.yml").write_text("site: {title: Example}\n")
    (repository / "scripts").mkdir()
    (tool / "tools" / "knowledge").mkdir(parents=True)
    (tool / "tools" / "knowledge" / "publish.py").write_text("")
    interpreter = tool / "python"
    interpreter.write_text("")
    paths = refresh.RefreshPaths(repository, tool, interpreter, tmp_path / "site")
    _site(paths.site, "previous")
    return paths


def _site(site: Path, content: str) -> None:
    site.mkdir(parents=True, exist_ok=True)
    node = {"id": "unitary_shimura.example", "kind": "theorem", "status": "proved"}
    page = "RepresentationTheory/RealCoveringGroups/example.html"
    (site / "node_payloads").mkdir()
    (site / "node_payloads" / "unitary_shimura_example.json").write_text(
        json.dumps({**node, "href": page}))
    (site / page).parent.mkdir(parents=True)
    (site / page).write_text(content)
    for name in ("index.html", "graph.js", "graph.html", "dep_graph_document.html",
                 "RepresentationTheory/RealCoveringGroups/index.html"):
        (site / name).write_text(content)
    (site / "graph.json").write_text(json.dumps({"nodes": [node], "edges": []}))
    topics = ["Foundations", "AlgebraicGroups", "RepresentationTheory"]
    (site / "graph_topics.json").write_text(json.dumps({"topics": [{"id": t} for t in topics]}))
    (site / "graph_topics_hierarchy.json").write_text(json.dumps({"topics": {t: {} for t in topics}}))


def _fake_modules(monkeypatch, after_publish=None):
    calls = []

    def run(paths, module, *args):
        calls.append(module)
        if module.endswith(".publish"):
            _site(Path(args[1]), "replacement")
            if after_publish:
                after_publish(paths, Path(args[1]))

    monkeypatch.setattr(refresh, "run_module", run)
    monkeypatch.setattr(refresh, "prepare_snapshot", lambda site, paths: calls.append("prepare"))
    monkeypatch.setattr(refresh, "verify_snapshot_configuration", lambda paths: None)
    return calls


def test_success_replaces_only_complete_site_once(tmp_path, monkeypatch):
    paths = _paths(tmp_path)
    calls = _fake_modules(monkeypatch)
    refresh.refresh(paths)
    assert (paths.site / "index.html").read_text() == "replacement"
    assert calls == ["tools.knowledge.check", "tools.knowledge.lean_reverse_check",
                     "tools.knowledge.publish", "prepare"]
    record = json.loads((paths.site / "publication.json").read_text())
    assert record["source_digest_sha256"] == refresh.manifest_digest(record["source_files_sha256"])
    assert record["verification"]["lean_compilation_performed"] is False
    assert record["verification"]["current_working_tree_verified"] is False
    assert not list(tmp_path.glob(".site.refresh*"))


def test_failed_publisher_preserves_previous_site(tmp_path, monkeypatch):
    paths = _paths(tmp_path)
    calls = _fake_modules(monkeypatch)

    def fail(paths, module, *args):
        if module.endswith(".publish"):
            Path(args[1]).mkdir()
            (Path(args[1]) / "index.html").write_text("incomplete")
            raise subprocess.CalledProcessError(1, module)

    monkeypatch.setattr(refresh, "run_module", fail)
    with pytest.raises(subprocess.CalledProcessError):
        refresh.refresh(paths)
    assert (paths.site / "index.html").read_text() == "previous"
    assert "prepare" not in calls
    assert not list(tmp_path.glob(".site.refresh*"))


def test_exclusive_lock_refuses_another_writer(tmp_path, monkeypatch):
    paths = _paths(tmp_path)
    calls = _fake_modules(monkeypatch)
    with refresh.output_lock(paths.site):
        with pytest.raises(RuntimeError, match="Another refresh owns"):
            refresh.refresh(paths)
        assert (tmp_path / ".site.refresh.lock").exists()
    assert calls == []
    assert (paths.site / "index.html").read_text() == "previous"


@pytest.mark.parametrize("change", ["edit", "add", "remove"])
def test_source_changes_during_copy_prevent_replacement(tmp_path, monkeypatch, change):
    paths = _paths(tmp_path)
    source = paths.knowledge / "statement.md"
    source.write_text("Original statement")

    copy = refresh.shutil.copy2

    def alter(original, target):
        result = copy(original, target)
        if original != source:
            return result
        if change == "edit":
            source.write_text("Revised statement")
        elif change == "add":
            (paths.knowledge / "new.md").write_text("New statement")
        else:
            source.unlink()
        return result

    calls = _fake_modules(monkeypatch)
    monkeypatch.setattr(refresh.shutil, "copy2", alter)
    with pytest.raises(RuntimeError, match="Sources changed while being copied"):
        refresh.refresh(paths)
    assert calls == []
    assert (paths.site / "index.html").read_text() == "previous"
    assert not list(tmp_path.glob(".site.refresh*"))


def test_live_edits_after_capture_do_not_mix_or_abort_publication(tmp_path, monkeypatch):
    paths = _paths(tmp_path)
    source = paths.knowledge / "statement.md"
    source.write_text("Original statement")
    config = (paths.knowledge / "mdblueprint.yml").read_bytes()

    def alter(copied, build):
        source.write_text("Later working-tree statement")
        assert copied.repository != paths.repository
        assert (copied.knowledge / "statement.md").read_text() == "Original statement"
        assert (copied.knowledge / "mdblueprint.yml").read_bytes() == config

    _fake_modules(monkeypatch, alter)
    refresh.refresh(paths)
    assert (paths.site / "index.html").read_text() == "replacement"
    assert source.read_text() == "Later working-tree statement"


def test_captured_templates_remain_readable_by_jinja(tmp_path):
    from jinja2 import Environment, FileSystemLoader

    paths = _paths(tmp_path)
    templates = paths.mdblueprint / "tools" / "knowledge" / "templates"
    templates.mkdir()
    (templates / "index.html").write_text("{{ title }}", encoding="utf-8")
    copied, _ = refresh.capture_sources(paths, tmp_path / "snapshot")
    environment = Environment(loader=FileSystemLoader(
        str(copied.mdblueprint / "tools" / "knowledge" / "templates")))
    assert environment.get_template("index.html").render(title="ABPTV") == "ABPTV"


@pytest.mark.skipif(os.name != "nt", reason="Windows extended-length paths")
def test_long_private_source_paths_remain_readable_by_checks(tmp_path):
    paths = _paths(tmp_path)
    source = paths.knowledge / ("section" * 12) / "statement.md"
    source.parent.mkdir()
    source.write_text("Original statement", encoding="utf-8")
    destination = tmp_path / ("a" * 80) / "snapshot"
    copied, manifest = refresh.capture_sources(paths, destination)
    copied_source = copied.knowledge / source.relative_to(paths.knowledge)
    assert len(str(copied_source)) > 260
    assert refresh.source_manifest(copied) == manifest
    result = subprocess.run(
        [sys.executable, "-c", "import sys; from pathlib import Path; print(Path(sys.argv[1]).read_text())",
         str(copied_source)],
        cwd=copied.repository, capture_output=True, text=True, check=True,
    )
    assert result.stdout.strip() == "Original statement"


@pytest.mark.skipif(os.name != "nt", reason="Windows extended-length paths")
@pytest.mark.parametrize("source_changes", [False, True])
def test_long_private_sources_are_removed_after_success_or_source_change(tmp_path, monkeypatch,
                                                                        source_changes):
    paths = _paths(tmp_path)
    source = paths.knowledge / ("section" * 12) / "statement.md"
    source.parent.mkdir()
    source.write_text("Original statement", encoding="utf-8")
    mkdtemp = refresh.tempfile.mkdtemp
    monkeypatch.setattr(refresh.tempfile, "mkdtemp",
                        lambda *, prefix, dir: mkdtemp(prefix=prefix + "x" * 80, dir=dir))
    copy = refresh.shutil.copy2
    copied_long_source = []

    def inspect_copy(original, target):
        result = copy(original, target)
        if original == source:
            assert len(str(target)) > 260
            copied_long_source.append(target)
            if source_changes:
                source.write_text("Changed statement", encoding="utf-8")
        return result

    monkeypatch.setattr(refresh.shutil, "copy2", inspect_copy)
    _fake_modules(monkeypatch)
    if source_changes:
        with pytest.raises(RuntimeError, match="Sources changed while being copied"):
            refresh.refresh(paths)
    else:
        refresh.refresh(paths)
    assert copied_long_source and not copied_long_source[0].exists()
    assert not list(tmp_path.glob(".site.refresh*"))
    assert (paths.site / "index.html").read_text() == ("previous" if source_changes else "replacement")


def test_edit_of_private_copy_prevents_replacement(tmp_path, monkeypatch):
    paths = _paths(tmp_path)

    def alter(copied, build):
        (copied.knowledge / "statement.md").write_text("Unexpected writer")

    _fake_modules(monkeypatch, alter)
    with pytest.raises(RuntimeError, match="private publication sources changed"):
        refresh.refresh(paths)
    assert (paths.site / "index.html").read_text() == "previous"


def test_inconsistent_payload_preserves_previous_site(tmp_path, monkeypatch):
    paths = _paths(tmp_path)

    def alter(paths, build):
        path = build / "node_payloads" / "unitary_shimura_example.json"
        payload = json.loads(path.read_text())
        payload["status"] = "staged"
        path.write_text(json.dumps(payload))

    _fake_modules(monkeypatch, alter)
    with pytest.raises(ValueError, match="Graph and statement record disagree"):
        refresh.refresh(paths)
    assert (paths.site / "index.html").read_text() == "previous"


def test_failed_install_restores_previous_site(tmp_path, monkeypatch):
    paths = _paths(tmp_path)
    _fake_modules(monkeypatch)
    replace = Path.replace

    def fail_new_site(path, target):
        if path.name == "build":
            raise OSError("File is in use")
        return replace(path, target)

    monkeypatch.setattr(Path, "replace", fail_new_site)
    with pytest.raises(OSError, match="File is in use"):
        refresh.refresh(paths)
    assert (paths.site / "index.html").read_text() == "previous"
    assert not list(tmp_path.glob(".site.refresh*"))


def test_temporary_lean_proofs_are_excluded_from_the_snapshot(tmp_path):
    paths = _paths(tmp_path)
    lean = paths.repository / "lean"
    source = lean / "LanglandsLean/Example.lean"
    source.parent.mkdir(parents=True)
    source.write_text("theorem exampleTheorem : True := trivial\n")
    draft = lean / "tmp/prop81/Example.lean"
    draft.parent.mkdir(parents=True)
    draft.write_text("theorem exampleTheorem : True := sorry\n")

    captured, manifest = refresh.capture_sources(paths, tmp_path / "captured")

    assert "repository/lean/LanglandsLean/Example.lean" in manifest
    assert "repository/lean/tmp/prop81/Example.lean" not in manifest
    assert not (captured.repository / "lean/tmp").exists()


def test_configured_dependency_sources_are_copied_and_fingerprinted(tmp_path):
    paths = _paths(tmp_path)
    (paths.knowledge / "mdblueprint.yml").write_text(
        "lean:\n  repositories:\n  - id: mathlib\n"
        "    local_path: ../../lean/.lake/packages/mathlib\n")
    dependency = paths.repository / "lean/.lake/packages/mathlib/Mathlib/Example.lean"
    dependency.parent.mkdir(parents=True)
    dependency.write_text("def suppliedDefinition : Nat := 1\n")
    cached = dependency.parents[1] / ".lake/build/Unused.lean"
    cached.parent.mkdir(parents=True)
    cached.write_text("This is not a source input.\n")
    captured, manifest = refresh.capture_sources(paths, tmp_path / "captured")
    relative = "lean/.lake/packages/mathlib/Mathlib/Example.lean"
    assert (captured.repository / relative).read_bytes() == dependency.read_bytes()
    assert "repository/" + relative in manifest
    assert not any("Unused.lean" in name for name in manifest)
    dependency.write_text("def suppliedDefinition : Nat := 2\n")
    assert refresh.source_manifest(paths) != manifest


def test_failed_restore_preserves_recovery_directory(tmp_path, monkeypatch):
    paths = _paths(tmp_path)
    _fake_modules(monkeypatch)
    replace = Path.replace

    def fail(path, target):
        if path.name in ("build", "previous"):
            raise OSError("File is in use")
        return replace(path, target)

    monkeypatch.setattr(Path, "replace", fail)
    with pytest.raises(RuntimeError, match="files are preserved"):
        refresh.refresh(paths)
    previous = list(tmp_path.glob(".site.refresh-*/previous/index.html"))
    assert len(previous) == 1
    assert previous[0].read_text() == "previous"
    assert not (tmp_path / ".site.refresh.lock").exists()


@pytest.mark.parametrize("target", ["repository", "repository/docs", "mdblueprint", ".", "unrelated"])
def test_unsafe_destination_is_refused(tmp_path, target):
    paths = _paths(tmp_path)
    site = tmp_path / target
    site.mkdir(parents=True, exist_ok=True)
    protected = site / "keep.txt"
    protected.write_text("Keep")
    unsafe = refresh.RefreshPaths(paths.repository, paths.mdblueprint, paths.python, site)
    with pytest.raises(ValueError):
        refresh.refresh(unsafe)
    assert protected.read_text() == "Keep"
