#!/usr/bin/env python3
"""Check and refresh a local blueprint without building Lean or publishing remotely."""

from __future__ import annotations

import argparse
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Iterator

import yaml

if __package__:
    from .blueprint_validation import verify_artifacts
else:
    from blueprint_validation import verify_artifacts


REPOSITORY = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class RefreshPaths:
    repository: Path
    mdblueprint: Path
    python: Path
    site: Path

    @property
    def knowledge(self) -> Path:
        return self.repository / "docs" / "knowledge"


def validate_paths(paths: RefreshPaths) -> None:
    """Refuse source trees, their ancestors, and unrelated existing directories."""
    site = paths.site.resolve()
    if paths.site.is_symlink() or (
        paths.site.exists()
        and getattr(paths.site.lstat(), "st_file_attributes", 0) & 0x400
    ):
        raise ValueError(f"The output must not be a symbolic link or junction: {paths.site}")
    for protected in (paths.repository, paths.mdblueprint):
        protected = protected.resolve()
        if site.is_relative_to(protected) or protected.is_relative_to(site):
            raise ValueError(f"The output overlaps a protected source directory: {site}")
    if not (paths.knowledge / "mdblueprint.yml").is_file():
        raise ValueError(f"Knowledge configuration not found: {paths.knowledge}")
    if not (paths.mdblueprint / "tools" / "knowledge" / "publish.py").is_file():
        raise ValueError(f"mdblueprint checkout not found: {paths.mdblueprint}")
    if not paths.python.is_file():
        raise ValueError(f"Python interpreter not found: {paths.python}; supply --python")
    if site.exists() and not (
        site.is_dir()
        and all((site / name).is_file() for name in ("index.html", "graph.json", "graph.js"))
        and (site / "node_payloads").is_dir()
        and not (site / ".git").exists()
    ):
        raise ValueError(f"Refusing to replace a directory that is not a generated blueprint: {site}")


@contextmanager
def output_lock(site: Path) -> Iterator[None]:
    """Only one refresh may replace this output; an existing lock is never removed."""
    lock = site.parent / f".{site.name}.refresh.lock"
    try:
        descriptor = os.open(lock, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
    except FileExistsError as error:
        raise RuntimeError(
            f"Another refresh owns {lock}. Check its process before removing a stale lock."
        ) from error
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8") as stream:
            json.dump({"pid": os.getpid(), "site": str(site)}, stream)
        yield
    finally:
        lock.unlink()


def source_files(paths: RefreshPaths) -> dict[str, Path]:
    """Name all inputs relative to the private publication copy."""
    selections = (
        ("repository/docs/knowledge", paths.knowledge, {".md", ".yml", ".yaml", ".json", ".bib"}),
        ("repository/lean", paths.repository / "lean", {".lean"}),
        ("repository/scripts", paths.repository / "scripts", {".py"}),
        ("mdblueprint/tools", paths.mdblueprint / "tools", {".py", ".html", ".js", ".css"}),
    )
    result = {}
    for prefix, root, suffixes in selections:
        for directory, folders, names in os.walk(root):
            excluded = {".lake", ".git", "__pycache__"}
            if prefix == "repository/lean" and Path(directory) == root:
                excluded.add("tmp")
            folders[:] = [name for name in folders if name not in excluded]
            for name in names:
                if Path(name).suffix in suffixes:
                    path = Path(directory) / name
                    result[prefix + "/" + path.relative_to(root).as_posix()] = path
    # Explicitly configured dependency sources are mathematical inputs too.
    # The ordinary project walk omits .lake, which also contains these sources.
    config = yaml.safe_load((paths.knowledge / "mdblueprint.yml").read_text(encoding="utf-8-sig")) or {}
    for repository in (config.get("lean") or {}).get("repositories", []):
        declared = repository.get("local_path")
        if not declared:
            continue
        source = Path(os.path.abspath(paths.knowledge / declared))
        project = Path(os.path.abspath(paths.repository))
        if not source.is_relative_to(project):
            raise ValueError("Snapshot publication requires project-relative Lean paths: " + str(source))
        relative = source.relative_to(project)
        if ".lake" not in relative.parts:
            continue
        if not source.is_dir():
            raise ValueError("Configured Lean dependency is missing: " + str(source))
        for directory, folders, names in os.walk(source):
            folders[:] = [name for name in folders if name not in {".lake", ".git", "__pycache__"}]
            for name in names:
                if Path(name).suffix == ".lean":
                    path = Path(directory) / name
                    result["repository/" + relative.as_posix() + "/" + path.relative_to(source).as_posix()] = path
    return dict(sorted(result.items()))


def source_manifest(paths: RefreshPaths) -> dict[str, str]:
    files = source_files(paths)
    result = {}
    for name, path in files.items():
        before = path.stat()
        content = path.read_bytes()
        after = path.stat()
        if (before.st_mtime_ns, before.st_size) != (after.st_mtime_ns, after.st_size):
            raise RuntimeError(f"Source changed while it was being read: {path}")
        result[name] = sha256(content).hexdigest()
    if files != source_files(paths):
        raise RuntimeError("Source files were added or removed while they were being read")
    return result


def manifest_digest(manifest: dict[str, str]) -> str:
    return sha256(json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def filesystem_path(path: Path) -> Path:
    """Keep nested Windows file operations independent of the MAX_PATH limit."""
    path = path.resolve()
    if os.name == "nt":
        spelling = str(path)
        if not spelling.startswith("\\\\?\\"):
            path = Path("\\\\?\\UNC\\" + spelling[2:] if spelling.startswith("\\\\")
                        else "\\\\?\\" + spelling)
    return path


def capture_sources(paths: RefreshPaths, destination: Path) -> tuple[RefreshPaths, dict[str, str]]:
    """Require stable sources only while making a private, complete copy."""
    compiler_destination = destination.resolve() / "m"
    # Preserve this spelling in every subsequent reader, not only copy2.
    destination = filesystem_path(destination)
    before = source_manifest(paths)
    for name, source in source_files(paths).items():
        area, relative = name.split("/", 1)
        target = destination / ("r" if area == "repository" else "m") / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, target)
    # Jinja joins template names with POSIX separators, which Windows rejects
    # after an extended-length prefix. Keep the compiler's short path ordinary;
    # the deeply nested mathematical sources retain their extended-length path.
    copied = RefreshPaths(destination / "r", compiler_destination, paths.python, paths.site)
    (copied.repository / "lean").mkdir(parents=True, exist_ok=True)
    if source_manifest(paths) != before or source_manifest(copied) != before:
        raise RuntimeError("Sources changed while being copied; the existing preview was preserved. Retry after the current save finishes.")
    return copied, before


def verify_snapshot_configuration(paths: RefreshPaths) -> None:
    """Prevent an absolute or external Lean path from reading the live project."""
    program = """
import sys
from pathlib import Path
from tools.knowledge.config import load_project_config
root, repository = map(Path, sys.argv[1:])
config = load_project_config(root)
for entry in config.lean.repositories.values():
    if not entry.local_path.is_relative_to(repository):
        raise ValueError('Snapshot publication requires project-relative Lean paths: ' + str(entry.local_path))
"""
    subprocess.run([str(paths.python), "-X", "utf8", "-c", program,
                    str(paths.knowledge), str(paths.repository)], cwd=paths.mdblueprint, check=True)


def prepare_snapshot(site: Path, paths: RefreshPaths) -> None:
    """Use both the catalogue and rendering scripts from the same copy."""
    program = """
import sys
from pathlib import Path
from scripts.blueprint_preview import prepare_preview
prepare_preview(Path(sys.argv[1]), knowledge_root=Path(sys.argv[2]))
"""
    subprocess.run([str(paths.python), "-X", "utf8", "-c", program,
                    str(site), str(paths.knowledge)], cwd=paths.repository, check=True)


def run_module(paths: RefreshPaths, module: str, *arguments: str) -> None:
    print(f"Checking {module}" if module.endswith("check") else f"Generating with {module}", flush=True)
    program = """
import runpy
import sys
sys.path.insert(0, sys.argv[1])
from scripts.mdblueprint_support import install_lean_index_compatibility
install_lean_index_compatibility()
module = sys.argv[2]
sys.argv = [module, *sys.argv[3:]]
runpy.run_module(module, run_name='__main__')
"""
    subprocess.run(
        [str(paths.python), "-X", "utf8", "-c", program, str(paths.repository), module, *arguments],
        cwd=paths.mdblueprint, check=True,
    )


def verify_site(site: Path, paths: RefreshPaths) -> None:
    verify_artifacts(site)
    graph = json.loads((site / "graph.json").read_text(encoding="utf-8"))
    ids = {node["id"] for node in graph["nodes"]}
    if len(ids) != len(graph["nodes"]):
        raise ValueError("The published graph contains repeated mathematical identities")
    for edge in graph["edges"]:
        if edge["from"] not in ids or edge["to"] not in ids:
            raise ValueError("The published graph contains an absent endpoint")
    for node in graph["nodes"]:
        payload = json.loads((site / "node_payloads" / (node["id"].replace(".", "_") + ".json"))
                             .read_text(encoding="utf-8"))
        if any(payload.get(key) != node.get(key) for key in ("id", "status", "kind")):
            raise ValueError(f"Graph and statement record disagree: {node['id']}")
        page = (site / payload["href"]).resolve()
        if not page.is_relative_to(site.resolve()) or not page.is_file():
            raise ValueError(f"Published statement page is missing or outside the site: {node['id']}")
    for name in ("graph.js", "graph.html", "dep_graph_document.html",
                 "RepresentationTheory/RealCoveringGroups/index.html"):
        if not (site / name).is_file():
            raise ValueError(f"Published preview file is missing: {name}")


def install_site(build: Path, site: Path, previous: Path) -> None:
    """Keep the previous publication until its complete replacement is available."""
    had_site = site.exists()
    if had_site:
        site.replace(previous)
    try:
        build.replace(site)
    except BaseException:
        if had_site:
            try:
                previous.replace(site)
            except OSError as error:
                raise RuntimeError(
                    f"Could not restore the previous site; its files are preserved at {previous}"
                ) from error
        raise


def refresh(paths: RefreshPaths) -> None:
    validate_paths(paths)
    site = paths.site.resolve()
    site.parent.mkdir(parents=True, exist_ok=True)
    with output_lock(site):
        validate_paths(paths)
        work = Path(tempfile.mkdtemp(prefix=f".{site.name}.refresh-", dir=site.parent)).resolve()
        build, previous = work / "build", work / "previous"
        installed = False
        try:
            copied, manifest = capture_sources(paths, work / "s")
            captured_at = datetime.now(timezone.utc).isoformat()
            verify_snapshot_configuration(copied)
            run_module(copied, "tools.knowledge.check", str(copied.knowledge))
            run_module(copied, "tools.knowledge.lean_reverse_check", str(copied.knowledge))
            run_module(copied, "tools.knowledge.publish", str(copied.knowledge), str(build))
            prepare_snapshot(build, copied)
            verify_site(build, copied)
            if source_manifest(copied) != manifest:
                raise RuntimeError("The private publication sources changed; the existing preview was preserved.")
            record = {
                "schema_version": 1,
                "source_repository": str(paths.repository),
                "captured_at_utc": captured_at,
                "generated_at_utc": datetime.now(timezone.utc).isoformat(),
                "source_digest_sha256": manifest_digest(manifest),
                "source_files_sha256": manifest,
                "verification": {
                    "source": "private source snapshot",
                    "structural_and_reverse_reference_checks": True,
                    "generated_artifact_checks": True,
                    "lean_index_compatibility": "named explicit universe parameters",
                    "lean_compilation_performed": False,
                    "current_working_tree_verified": False,
                },
            }
            (build / "publication.json").write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            validate_paths(paths)
            install_site(build, site, previous)
            installed = True
            print(f"Local blueprint refreshed: {site}", flush=True)
        finally:
            # A failed rollback leaves the old site here for manual recovery.
            if installed or not previous.exists():
                cleanup = work.resolve()
                if (cleanup != work or cleanup.parent != site.parent
                        or not cleanup.name.startswith(f".{site.name}.refresh-")):
                    raise RuntimeError(f"Refusing cleanup outside the refresh directory: {work}")
                try:
                    shutil.rmtree(filesystem_path(cleanup))
                except OSError as error:
                    print(f"Temporary publication retained at {work}: {error}", file=sys.stderr)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, default=REPOSITORY.parent / "tmp" / "site")
    parser.add_argument("--mdblueprint-root", type=Path,
                        default=Path(os.environ.get("MDBLUEPRINT_ROOT", REPOSITORY.parent / "tmp" / "mdblueprint")))
    parser.add_argument("--python", type=Path, help="Python with mdblueprint dependencies installed")
    args = parser.parse_args(argv)
    mdblueprint = args.mdblueprint_root.expanduser().resolve()
    interpreter = args.python or mdblueprint / ".venv" / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
    paths = RefreshPaths(REPOSITORY, mdblueprint, interpreter.expanduser().absolute(), args.site.expanduser().absolute())
    try:
        refresh(paths)
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"Blueprint refresh failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
