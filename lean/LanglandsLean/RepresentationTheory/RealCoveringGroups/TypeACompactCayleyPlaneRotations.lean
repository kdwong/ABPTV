import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorNormalizedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyAtlas

/-! # The standard plane rotations in the compact special linear subgroup -/

noncomputable section

open Matrix LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor TypeACompactCayley SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]

local notation "M" => Matrix J J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "K" => specialLinearOrthogonalSubgroup J
set_option quotPrecheck false in
local notation "Iₗ" j:arg => 𝓘(ℝ, ↥(specialLinearCofactorSpace j))
set_option quotPrecheck false in
local notation "Iₖ" => 𝓘(ℝ, ↥(LieAlgebra.Orthogonal.so J ℝ).toSubmodule)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "compactEquiv" => (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J))

local instance typeACayleyPlaneRegularity (j : J) : LieGroup (Iₗ j) (minSmoothness ℝ 3) SL :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical plane rotation in the compact subgroup of the
special linear group has the rank-one block differential.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeACompactCayleyPlaneRotation_from_differential
    (j : J) (e : (Fin 2 ⊕ β) ≃ J) :
    ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Iₗ j) SL,
      (∀ X : GroupLieAlgebra I₂ (RealCoveringGroup.RealSL 2),
        mfderiv I₂ (Iₗ j) (typeASpecialLinearPlaneInclusion e) 1 X = φ (sl2TangentLieEquiv X)) ∧
      IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₖ) (K).subtype φ
        (compactEquiv ∘ typeACompactPlaneRotation e) := by
  obtain ⟨φ, hφ, hrot⟩ := exists_typeACofactorPlaneRotation_from_differential j e
  refine ⟨φ, hφ, contMDiff_specialOrthogonal_to_typeACompactCayley.comp hrot.1,
    (congrArg compactEquiv hrot.2.1).trans (map_one compactEquiv), ?_, ?_⟩
  · intro s t
    exact (congrArg compactEquiv (hrot.2.2.1 s t)).trans (map_mul compactEquiv _ _)
  · exact hrot.2.2.2

set_option backward.isDefEq.respectTransparency false in
/-- An exponential curve with one of the two signed coordinate
generators is the canonical compact rotation with the corresponding
parameter orientation.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem typeACompactCayleyRotation_eq_or_reverse_of_matrixExp
    (j : J) (e : (Fin 2 ⊕ β) ≃ J) (η : ℝ → K)
    (c : ℝ) (hc : c = 1 ∨ c = -1)
    (hη : ∀ t, (η t).val.val =
      NormedSpace.exp (t • c • (Matrix.single (e (.inl 0)) (e (.inl 1)) (1 : ℝ) -
        Matrix.single (e (.inl 1)) (e (.inl 0)) 1) : M)) :
    η = (compactEquiv ∘ typeACompactPlaneRotation e) ∨
      η = (fun t ↦ compactEquiv (typeACompactPlaneRotation e (-t))) := by
  rcases hc with rfl | rfl
  · left
    funext t
    apply Subtype.ext
    apply Subtype.ext
    change (η t).val.val = (specialOrthogonalToSpecialLinear J
      (typeACompactPlaneRotation e t)).val
    exact (hη t).trans (by simpa only [one_smul] using
      (typeACofactor_planeRotation_matrixExp j e t).symm)
  · right
    funext t
    apply Subtype.ext
    apply Subtype.ext
    change (η t).val.val = (specialOrthogonalToSpecialLinear J
      (typeACompactPlaneRotation e (-t))).val
    exact (hη t).trans (by simpa only [neg_smul, one_smul, smul_neg] using
      (typeACofactor_planeRotation_matrixExp j e (-t)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Either parameter orientation gives the same coordinate
transposition as the standard quarter turn.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeACompactNormalizer_signedQuarter
    (e : (Fin 2 ⊕ β) ≃ J) (η : ℝ → K)
    (hη : η = (compactEquiv ∘ typeACompactPlaneRotation e) ∨
      η = (fun t ↦ compactEquiv (typeACompactPlaneRotation e (-t)))) :
    let A := specialLinearDiagonalCartan J
    ∃ g : ↥(K ⊓ Subgroup.normalizer (A : Set SL)),
      g.val = (η (Real.pi / 2)).val ∧
      typeACompactNormalizerPermutation g = Equiv.swap (e (.inl 0)) (e (.inl 1)) := by
  obtain ⟨g, hg, hperm⟩ := exists_typeACompactNormalizer_quarter e
  rcases hη with hη | hη
  · rw [hη]
    exact ⟨g, hg, hperm⟩
  · rw [hη]
    refine ⟨g⁻¹, ?_, ?_⟩
    · let t : ℝ := Real.pi / 2
      have hn : typeACompactPlaneRotation e (-t) = (typeACompactPlaneRotation e t)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← typeACompactPlaneRotation_add, neg_add_cancel, typeACompactPlaneRotation_zero]
      change g.val⁻¹ = specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation e (-t))
      rw [hg, hn, map_inv]
    · rw [map_inv, hperm, Equiv.swap_inv]

end Langlands.RealCoveringGroups
