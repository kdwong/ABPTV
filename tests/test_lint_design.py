from pathlib import Path

import pytest

from scripts.lint_design import lint_project


def _sources(root: Path, *, area="nodes", module_topic="RepresentationTheory/RealCoveringGroups",
             node_topic="AlgebraicGroups.Tori", kind="def"):
    node = root / "docs" / "knowledge" / area / node_topic / "05_section" / "object.md"
    node.parent.mkdir(parents=True)
    node.write_text(f"---\nid: test.object\nprimary_topic: {node_topic}\n---\n",
                    encoding="utf-8")
    source = root / "lean" / "LanglandsLean" / module_topic / "Example.lean"
    source.parent.mkdir(parents=True)
    source.write_text(f"/-- Object.\nBlueprint: test.object\n-/\n{kind} object := True\n",
                      encoding="utf-8")


@pytest.mark.parametrize("area", ["nodes", "staged"])
def test_section_entries_are_checked_for_definition_placement(tmp_path, area):
    _sources(tmp_path, area=area)
    findings = lint_project(tmp_path)
    assert len(findings) == 1
    assert "[placement]" in findings[0]
    assert "primary_topic AlgebraicGroups.Tori" in findings[0]
    assert "file topic is RepresentationTheory.RealCoveringGroups" in findings[0]


@pytest.mark.parametrize("module_topic,node_topic", [
    ("AlgebraicGroups/Tori", "AlgebraicGroups.Tori"),
    ("RepresentationTheory/RealCoveringGroups", "RepresentationTheory.RealCoveringGroups"),
    ("RepresentationTheory/RealCoveringGroups/PseudosphericalExtension",
     "RepresentationTheory.RealCoveringGroups"),
    ("AlgebraicGeometry", "AlgebraicGroups.AffineGroupSchemes"),
])
def test_correct_topic_and_historical_affine_location_are_accepted(tmp_path, module_topic, node_topic):
    _sources(tmp_path, module_topic=module_topic, node_topic=node_topic)
    assert lint_project(tmp_path) == []


def test_theorem_may_witness_a_result_in_another_topic(tmp_path):
    _sources(tmp_path, kind="theorem")
    assert lint_project(tmp_path) == []


@pytest.mark.parametrize("type_expr,pinned", [
    ("CommRingCat.of.{u} k", True),
    ("FGModuleCat.{u} ℤ", True),
    ("CommRingCat.of k", False),
])
def test_explicit_universes_of_split_tori(tmp_path, type_expr, pinned):
    _sources(tmp_path, module_topic="AlgebraicGroups/Tori")
    example = next((tmp_path / "lean").rglob("Example.lean"))
    example.write_text(f"universe u\n#check {type_expr}\n", encoding="utf-8")
    findings = lint_project(tmp_path)
    assert any("[universe]" in line for line in findings) == (not pinned)
