import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCompactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.OpenSubgroupLieStructure
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Embedded Lie structure of the original Cartan fixed subgroup

The real points of the algebraic fixed subgroup are identified with the
original fixed subgroup by the real-point inclusion. The transported Lie
structure has the original subgroup operations and subspace topology.

## Knowledge base

The home entry is `unitary_shimura.cartan_fixed_lie_structure`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Topology
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted originalCompactComponentsLieGroup

set_option backward.isDefEq.respectTransparency false in
/-- A smooth affine real algebraic group embedded by a closed immersion
gives an embedded Lie structure on the image of its real points. -/
theorem exists_lieGroup_realGroupHom_range
    {G Q : Grp (Over (Spec R))} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine Q.X.left] [Smooth Q.X.hom]
    (f : Q ⟶ G) (hf : IsClosedImmersion f.hom.hom.left) :
    let U := (realGroupHom f).range
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) U), let := c
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ U ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞ U.subtype ∧
        ∀ x : U, Function.Injective
          (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) U.subtype x) := by
  let i := f.hom.hom.left
  let : IsClosedImmersion i := hf
  let : i.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
  let : IsMonHom (i.asOver (Spec R)) := by
    change IsMonHom f.hom.hom
    infer_instance
  let : IsTopologicalGroup (S ⟶ G.X) := RealGroupPoints.topologicalGroup G
  let F := realGroupHom f
  obtain ⟨he, hs, hd⟩ : IsClosedEmbedding F ∧
      ContMDiff 𝓘(ℝ, Fin (realPointsDimension Q.X.left) → ℝ)
        𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞ F ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, Fin (realPointsDimension Q.X.left) → ℝ)
        𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) F x)) :=
    realPointsMap_smoothClosedEmbedding Q.X.left i
  let c := embeddedImageChartedSpace (V := Fin (realPointsDimension Q.X.left) → ℝ)
    F he.toIsEmbedding
  exact ⟨realPointsDimension Q.X.left, c, embeddedImage_lieGroup F he.toIsEmbedding,
    (embeddedImage_subtype_smoothEmbedding F he.toIsEmbedding hs hd).2⟩

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]

set_option backward.isDefEq.respectTransparency false in
/-- The real points of a smooth closed subgroup scheme give an embedded Lie
subgroup of the original real-point group. -/
theorem exists_lieGroup_subgroupSchemeRealPoints (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hS : Smooth (P : Grp (Over (Spec R))).X.hom) :
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) (subgroupSchemePoints G P S)),
      let := c
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (subgroupSchemePoints G P S) ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞
          (subgroupSchemePoints G P S).subtype ∧
        ∀ x : subgroupSchemePoints G P S, Function.Injective
          (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ)
            (subgroupSchemePoints G P S).subtype x) := by
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine (P : Grp (Over (Spec R))).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over (Spec R))).X.hom := hS
  exact exists_lieGroup_realGroupHom_range P.arrow hP

/-- The original real fixed subgroup of an algebraic involution has its
embedded Lie structure in the original real-point group. -/
theorem exists_lieGroup_cartanFixedSubgroup (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) :
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) (cartanFixedSubgroup θ)),
      let := c
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (cartanFixedSubgroup θ) ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞
          (cartanFixedSubgroup θ).subtype ∧
        ∀ x : cartanFixedSubgroup θ, Function.Injective
          (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ)
            (cartanFixedSubgroup θ).subtype x) := by
  let P := equalizerSubobject ϑ (𝟙 G)
  have hP : IsClosedSubgroupScheme G P := by
    exact isClosedSubgroupScheme_equalizer G ϑ (𝟙 G)
  obtain ⟨hs, heq⟩ := smooth_equalizer_and_realPoints_eq_cartanFixedSubgroup G ϑ hϑ θ hθ
  let F (H : Subgroup (S ⟶ G.X)) : Prop :=
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) H),
      let := c
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ H ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞ H.subtype ∧
        ∀ x : H, Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℝ)
          𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) H.subtype x)
  have h : F (subgroupSchemePoints G P S) := exists_lieGroup_subgroupSchemeRealPoints G P hP hs
  exact heq ▸ h

end Langlands.RealCoveringGroups
