import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricCenterSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricCenterRootCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexTorusCharacterValues
import Mathlib.Algebra.Module.Submodule.Union

/-! # The center on complex points and the Cartan determinant -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori LieAlgebra LieModule
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "Base" => Spec R
local notation "RP" G:arg => (specOver ℝ ℝ ⟶ (Grp.X G))
local notation "CP" G:arg => (specOver ℝ ℂ ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

local instance centerBoundOver (G : Grp (Over Base)) : G.X.left.Over Base := ⟨G.X.hom⟩
local instance centerBoundGrp (G : Grp (Over Base)) : GrpObj (G.X.left.asOver Base) := G.grp
local instance centerBoundTopology (G : Grp (Over Base)) : TopologicalSpace (RP G) :=
  realPointsTopology G.X.left
local instance centerBoundSmooth (G : Grp (Over Base)) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Base) := h
local instance centerBoundCharts (G : Grp (Over Base)) [IsAffine G.X.left] [Smooth G.X.hom] :
    ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (RP G) :=
  realPointsChartedSpace G.X.left
local instance centerBoundLieGroup (G : Grp (Over Base)) [IsAffine G.X.left] [Smooth G.X.hom] :
    LieGroup (Chart G) ∞ (RP G) := realPoints_lieGroup G.X.left
local instance centerBoundT2 (G : Grp (Over Base)) [IsAffine G.X.left] : T2Space (RP G) :=
  realPoints_t2Space G.X.left
local instance centerBoundRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance centerBoundFinite (G : Grp (Over Base)) [IsAffine G.X.left] [Smooth G.X.hom] :
    FiniteDimensional ℝ (Tangent G) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension G.X.left) → ℝ))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- If the simple-root pairing matrix has absolute determinant one or two,
its determinant bounds the center on complex points of the original group.

Blueprint: unitary_shimura.geometric_center_cartan_bound
-/
theorem finite_and_card_complexCenter_le_of_cartanDet
    (G : Grp (Over Base)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [IsKilling ℝ (Tangent G)]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over Base))) :
    let T := (P : Grp (Over Base))
    letI : IsClosedImmersion P.arrow.hom.hom.left := hP
    letI : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    letI : Smooth T.X.hom := hT.smooth
    letI : P.arrow.hom.hom.left.IsOver Base := ⟨Over.w P.arrow.hom.hom⟩
    let j : RP T →* RP G := ((yonedaGrp.map P.arrow).app (op (specOver ℝ ℝ))).hom
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] (e : Tangent T ≃ₗ[ℝ] a),
      (∀ v, (e v : Tangent G) = LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j v) →
      ∀ (χ : a.root → CharacterGroup R T) (c : a.root → CocharacterGroup R T),
      (∀ α v, characterTangentFunctional T (χ α) v = α.1 (e v)) →
      (∀ α, e (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap (c α))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1) →
      (∀ α, ∃ X : Tangent G, X ≠ 0 ∧
        IsAlgebraicAdjointWeight G.X.left T.X.left P.arrow.hom.hom.left (χ α) X) →
      ∀ (b : (IsKilling.rootSystem a).Base) [DecidableEq b.support],
      b.cartanMatrix.det ≠ 0 →
      b.cartanMatrix.det.natAbs ≤ 2 →
      Finite (Subgroup.center (CP G)) ∧
        Nat.card (Subgroup.center (CP G)) ≤ b.cartanMatrix.det.natAbs := by
  classical
  dsimp only
  let T := (P : Grp (Over Base))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  let : P.arrow.hom.hom.left.IsOver Base := ⟨Over.w P.arrow.hom.hom⟩
  intro a _ _ e he χ c hχ hc hX b _ hd hcard
  let j : RP T →* RP G := ((yonedaGrp.map P.arrow).app (op (specOver ℝ ℝ))).hom
  have he' (v : Tangent T) : (e v : Tangent G) =
      LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j v := he v
  have ha : (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap.range =
      a.toSubmodule := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      change LieGroups.homLieDifferential j v ∈ a.toSubmodule
      rw [← he' v]
      exact (e v).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, (he' _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  let Q := IsKilling.rootSystem a
  let v (i : b.support) := e.symm (b.toCoweightBasis i)
  have hv (i : b.support) :
      v i = mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap (c i))
        (1 : ℝˣ) (1 : ℝ) := by
    apply e.injective
    rw [hc]
    simp [v]
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := (b.toCoweightBasis.map e.symm).span_eq
  let M := b.cartanMatrix.transpose
  have hM (i j : b.support) : characterTangentFunctional T (χ j) (v i) = (M i j : ℝ) := by
    rw [hχ, hv, hc]
    exact (Q.algebraMap_pairingIn ℤ j i).symm
  have hdet : M.det = b.cartanMatrix.det := Matrix.det_transpose _
  obtain ⟨hfin, hbound⟩ := finite_and_card_complexPoints_trivial_on_characters T hT
    (fun i : b.support ↦ χ i) (fun i : b.support ↦ c i) v hv hspan M hM
    (hdet.symm ▸ hd) (hdet.symm ▸ hcard)
  let Z := Subgroup.center (CP G)
  let D := {t : CP T | ∀ i : b.support, pointAlgHom T.X.left t (characterCoordinate R (χ i)) = 1}
  obtain ⟨H, hH⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : a.root ↦ (i.1 : a →ₗ[ℝ] ℝ)) (fun i ↦ by
      by_contra! hz
      exact a.isNonZero_coe_root i (funext hz))
  have hpre (z : Z) : ∃ t : CP T, t ≫ P.arrow.hom.hom = (z : CP G) := by
    have hz := center_le_splitTorus_points_on_testScheme G P hP hT a ha H hH
      (specOver ℝ ℂ) z.property
    exact (mem_subgroupSchemePoints_iff G P (specOver ℝ ℂ) z.val).mp hz
  let lift (z : Z) := (hpre z).choose
  have hlift (z : Z) : lift z ≫ P.arrow.hom.hom = (z : CP G) := (hpre z).choose_spec
  let w (z : Z) : D := ⟨lift z, fun i ↦ by
    obtain ⟨X, hne, hw⟩ := hX i
    apply characterCoordinate_eq_one_of_complex_center G.X.left T.X.left
      P.arrow.hom.hom.left (χ i) X hne hw
    change lift z ≫ P.arrow.hom.hom ∈ Z
    rw [hlift]
    exact z.property⟩
  have hw : Function.Injective w := by
    intro z z' hh
    apply Subtype.ext
    simpa only [w, hlift] using congrArg (fun t : D ↦ t.val ≫ P.arrow.hom.hom) hh
  let : Finite D := hfin
  exact ⟨Finite.of_injective w hw, (Nat.card_le_card_of_injective w hw).trans (hdet ▸ hbound)⟩

end Langlands.RealCoveringGroups
