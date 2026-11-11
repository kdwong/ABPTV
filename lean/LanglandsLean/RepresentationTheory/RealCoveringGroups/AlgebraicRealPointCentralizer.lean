import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterGroupCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootCurves
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalExponentialTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusMatrix
import LanglandsLean.AlgebraicGeometry.AlgebraicSubgroup
import Mathlib.Tactic.LinearCombination

/-!
# Algebraic centralizers of real points

The home entry is `unitary_shimura.algebraic_imaginary_centralizer`.
The centralizer of a real point is the algebraic equalizer of conjugation
by that point and the identity. Its points and elementary factorizations
are described on the original algebraic group.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.Tori
open Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open LieAlgebra LieModule
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Line" => specOver ℝ (Polynomial ℝ)
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance algebraicCentralizerOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance algebraicCentralizerGrpObj (Q : Grp (Over S)) :
    GrpObj (Q.X.left.asOver S) := Q.grp

/-- The algebraic centralizer of the original real point is the subgroup
equalizing conjugation by that point and the identity.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
def algebraicRealPointCentralizer (G : Grp (Over S)) (s : pt ⟶ G.X) : Subobject G :=
  equalizerSubobject ((conjugationIsoByRealPoint G.X.left s).hom : G ⟶ G) (𝟙 G)

/-- An algebraic real-point centralizer is closed in a separated group.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem isClosedSubgroupScheme_algebraicRealPointCentralizer (G : Grp (Over S))
    [IsSeparated G.X.hom] (s : pt ⟶ G.X) :
    IsClosedSubgroupScheme G (algebraicRealPointCentralizer G s) :=
  isClosedSubgroupScheme_equalizer (B := G) G _ _

set_option backward.isDefEq.respectTransparency false in
/-- The real points of the algebraic equalizer form the ordinary centralizer
of the specified real point.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem subgroupSchemePoints_algebraicRealPointCentralizer (G : Grp (Over S)) (s : pt ⟶ G.X) :
    subgroupSchemePoints G (algebraicRealPointCentralizer G s) pt =
      Subgroup.centralizer ({s} : Set (pt ⟶ G.X)) := by
  ext x
  rw [algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff]
  change x ≫ conjugationByRealPoint G.X.left s = x ≫ 𝟙 G.X ↔ _
  rw [Category.comp_id, realPoint_comp_conjugationByRealPoint, MulAut.conj_apply,
    mul_inv_eq_iff_eq_mul, Subgroup.mem_centralizer_iff]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A curve in an affine algebraic group factors through the algebraic
centralizer if and only if all its real values belong to the real centralizer.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem mem_algebraicRealPointCentralizer_affineLine_iff (G : Grp (Over S))
    [IsAffine G.X.left] (s : pt ⟶ G.X) (u : Line ⟶ G.X) :
    u ∈ subgroupSchemePoints G (algebraicRealPointCentralizer G s) Line ↔
      ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u ∈
        subgroupSchemePoints G (algebraicRealPointCentralizer G s) pt := by
  simp only [algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff]
  constructor
  · intro h t
    simpa only [Category.assoc] using
      congrArg (fun f : Line ⟶ G.X ↦ specOverHom ℝ (Polynomial.aeval t) ≫ f) h
  · intro h
    apply affineLineHom_ext_of_realPoints (Z := G.X)
    intro t
    simpa only [Category.assoc] using h t

set_option backward.isDefEq.respectTransparency false in
/-- A split torus factors through the algebraic centralizer of the image
of any of its real points.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem mem_algebraicRealPointCentralizer_splitTorus {G A : Grp (Over S)}
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) (s : pt ⟶ A.X) :
    j.hom.hom ∈ subgroupSchemePoints G (algebraicRealPointCentralizer G (s ≫ j.hom.hom))
      A.X := by
  rw [algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff]
  change j.hom.hom ≫ conjugationByRealPoint G.X.left (s ≫ j.hom.hom) =
    j.hom.hom ≫ 𝟙 G.X
  rw [comp_conjugationByRealPoint, Category.comp_id, ← Category.assoc]
  let r : (A.X ⟶ A.X) →* (A.X ⟶ G.X) := ((yonedaGrp.map j).app (op A.X)).hom
  let b := realBaseStructureMap A.X ≫ s
  change r b * r (𝟙 A.X) * (r b)⁻¹ = r (𝟙 A.X)
  rw [← map_inv, ← map_mul, ← map_mul, hA.points_mul_comm b (𝟙 A.X), mul_inv_cancel_right]

end Langlands.RealCoveringGroups
