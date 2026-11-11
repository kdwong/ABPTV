from __future__ import annotations

import importlib
import os
from pathlib import Path

import pytest

from scripts.mdblueprint_support import install_lean_index_compatibility


@pytest.fixture
def indexer(monkeypatch):
    checkout = Path(os.environ.get("MDBLUEPRINT_ROOT",
                                   Path(__file__).resolve().parents[2] / "tmp" / "mdblueprint"))
    if not (checkout / "tools" / "knowledge" / "lean_index.py").is_file():
        pytest.skip("The installed mdblueprint extractor is required")
    monkeypatch.syspath_prepend(str(checkout))
    indexer = importlib.import_module("tools.knowledge.lean_index")
    original = indexer._extract_decl_name
    monkeypatch.setattr(indexer, "_extract_decl_name", original)
    return indexer, original


@pytest.mark.parametrize(("line", "expected"), [
    ("theorem isHarishChandraModule_algebraAction_of_subquotient.{u}",
     ("theorem", "isHarishChandraModule_algebraAction_of_subquotient")),
    ("theorem isHarishChandraModule_jointActionModuleLieHom_of_simpleSubquotient.{u}",
     ("theorem", "isHarishChandraModule_jointActionModuleLieHom_of_simpleSubquotient")),
    ("  @[simp] protected theorem Group.result.{u, v} (x : X) : P := by", ("theorem", "Group.result")),
    ("noncomputable def action'.{u₁, v} : P := value", ("def", "action'")),
])
def test_named_universe_suffix_is_indexed(indexer, line, expected):
    module, _ = indexer
    install_lean_index_compatibility()
    assert module._extract_decl_name(line) == expected


@pytest.mark.parametrize("line", [
    "theorem ordinary (x : X) : P := by", "instance : P := value",
    "instance {X : Type} : P X := value", "-- theorem comment.{u}",
    "theorem {x : X} : P := by", "theorem invalid.{} : P := by",
    "theorem invalid.{u+1} : P := by", "theorem invalid.{u}suffix : P := by",
    "theorem ordinary : P value.{u} := by",
])
def test_unrelated_or_invalid_heads_keep_upstream_behavior(indexer, line):
    module, original = indexer
    expected = original(line)
    install_lean_index_compatibility()
    assert module._extract_decl_name(line) == expected


def test_an_upstream_result_is_never_replaced(indexer, monkeypatch):
    module, _ = indexer
    calls = []

    def already_supported(line):
        calls.append(line)
        return "theorem", "upstream.result"

    monkeypatch.setattr(module, "_extract_decl_name", already_supported)
    install_lean_index_compatibility()
    line = "theorem result.{u} : P := by"
    assert module._extract_decl_name(line) == ("theorem", "upstream.result")
    assert calls == [line]


def test_installation_is_idempotent(indexer):
    module, _ = indexer
    install_lean_index_compatibility()
    first = module._extract_decl_name
    install_lean_index_compatibility()
    assert module._extract_decl_name is first


def test_full_index_retains_namespace_docstring_and_placeholder_check(indexer, tmp_path):
    module, _ = indexer
    source = tmp_path / "Example.lean"
    source.write_text("""namespace Example
/-- A universe-polymorphic assertion.
Blueprint: example.result
-/
theorem result.{u} (X : Type u) : True := by
  sorry
end Example
""", encoding="utf-8")
    install_lean_index_compatibility()
    index = module.index_lean_project(tmp_path)
    declaration = index.declarations["Example.result"]
    assert declaration.kind == "theorem"
    assert declaration.blueprint_nodes == ("example.result",)
    assert declaration.has_sorry
    assert "Example.result" in index.sorry_decls
    assert ".{u}" in declaration.signature
