import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixRootSystem

/-! # Root evaluations in paired odd orthogonal coordinates -/

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal LieModule Module
open Langlands.ClassicalAndExceptionalGroups Langlands.RootData

namespace Langlands.RealCoveringGroups

attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan LieRing.ofAssociativeRing

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- In the original paired coordinates the existing root evaluations are
exactly the signed coordinate functions and the signed sums on distinct
coordinates.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem typeB_pairedRootWeights_iff
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    {r : ℕ} [IsKilling ℝ (typeB (Fin r) ℝ)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (x : a ≃ₗ[ℝ] (Fin r → ℝ)) :
    let a₀ : LieSubalgebra ℝ (typeB (Fin r) ℝ) := typeBDiagonalCartan
    ∀ (u : a.root ≃ a₀.root),
      (∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H)))) →
      ∀ w : a → ℝ,
        (∃ α : a.root, ∀ H, α.1 H = w H) ↔
          (∃ (i : Fin r) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ H, w H = s * x H i) ∨
          ∃ (i j : Fin r), i ≠ j ∧ ∃ (s t : ℝ), (s = 1 ∨ s = -1) ∧
            (t = 1 ∨ t = -1) ∧ ∀ H, w H = s * x H i + t * x H j := by
  classical
  intro a₀ u hu w
  let P := IsKilling.rootSystem a₀
  let e := typeBDiagonalDualBasis (ι := Fin r)
  have he (i : Fin r) (H : a) : e i (typeBDiagonalLinearEquiv (-(x H))) = -(x H i) := by
    rw [typeBDiagonalDualBasis_apply]
    exact Matrix.diagonal_apply_eq _ _
  have hset : Set.range P.root = rootSetB e := range_root_typeBDiagonalCartan
  have hsign (z : ℝ) (hz : z = 1 ∨ z = -1) : -z = 1 ∨ -z = -1 := by
    rcases hz with rfl | rfl <;> simp
  constructor
  · rintro ⟨α, hα⟩
    have h : P.root (u α) ∈ rootSetB e := hset ▸ Set.mem_range_self (u α)
    rcases h with ⟨i, s, hs, h⟩ | ⟨i, j, hij, s, t, hs, ht, h⟩
    · refine Or.inl ⟨i, -s, hsign s hs, fun H ↦ ?_⟩
      rw [← hα, hu]
      change P.root (u α) (typeBDiagonalLinearEquiv (-(x H))) = _
      rw [h, LinearMap.smul_apply, he, smul_eq_mul, mul_neg, neg_mul]
    · refine Or.inr ⟨i, j, hij, -s, -t, hsign s hs, hsign t ht, fun H ↦ ?_⟩
      rw [← hα, hu]
      change P.root (u α) (typeBDiagonalLinearEquiv (-(x H))) = _
      rw [h]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [he i H, he j H, mul_neg, mul_neg, neg_mul, neg_mul]
  · rintro (⟨i, s, hs, h⟩ | ⟨i, j, hij, s, t, hs, ht, h⟩)
    · have hm : (-s) • e i ∈ Set.range P.root := by
        rw [hset]
        exact Or.inl ⟨i, -s, hsign s hs, rfl⟩
      obtain ⟨β, hβ⟩ := hm
      refine ⟨u.symm β, fun H ↦ ?_⟩
      rw [hu, u.apply_symm_apply, h]
      change P.root β (typeBDiagonalLinearEquiv (-(x H))) = _
      rw [hβ, LinearMap.smul_apply, he, smul_eq_mul, mul_neg, neg_mul, neg_neg]
    · have hm : (-s) • e i + (-t) • e j ∈ Set.range P.root := by
        rw [hset]
        exact Or.inr ⟨i, j, hij, -s, -t, hsign s hs, hsign t ht, rfl⟩
      obtain ⟨β, hβ⟩ := hm
      refine ⟨u.symm β, fun H ↦ ?_⟩
      rw [hu, u.apply_symm_apply, h]
      change P.root β (typeBDiagonalLinearEquiv (-(x H))) = _
      rw [hβ]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [he i H, he j H]
      ring

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
/-- The roots in the dual basis of the given split Cartan coordinates
form the standard type B root set.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem exists_rootSetB_of_typeB_pairedRootWeights
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    {r : ℕ} [IsKilling ℝ (typeB (Fin r) ℝ)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (x : a ≃ₗ[ℝ] (Fin r → ℝ)) :
    let a₀ : LieSubalgebra ℝ (typeB (Fin r) ℝ) := typeBDiagonalCartan
    ∀ (u : a.root ≃ a₀.root),
      (∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H)))) →
      ∃ e : Basis (Fin r) ℝ (Dual ℝ a), (∀ i H, e i H = x H i) ∧
        Set.range (IsKilling.rootSystem a).root = rootSetB e := by
  classical
  intro a₀ u hu
  let P := IsKilling.rootSystem a
  let e := ((Pi.basisFun ℝ (Fin r)).map x.symm).dualBasis
  have he (i : Fin r) (H : a) : e i H = x H i := by
    simp [e, Pi.basisFun_repr]
  refine ⟨e, he, ?_⟩
  ext w
  have hw : w ∈ Set.range P.root ↔ ∃ α : a.root, ∀ H, α.1 H = w H := by
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨α, fun _ ↦ rfl⟩
    · rintro ⟨α, hα⟩
      exact ⟨α, LinearMap.ext hα⟩
  change w ∈ Set.range P.root ↔ w ∈ rootSetB e
  rw [hw, typeB_pairedRootWeights_iff a x u hu]
  constructor
  · rintro (⟨i, s, hs, h⟩ | ⟨i, j, hij, s, t, hs, ht, h⟩)
    · exact Or.inl ⟨i, s, hs, LinearMap.ext (fun H ↦ by
        simpa only [LinearMap.smul_apply, smul_eq_mul, he] using h H)⟩
    · exact Or.inr ⟨i, j, hij, s, t, hs, ht, LinearMap.ext (fun H ↦ by
        simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he] using h H)⟩
  · rintro (⟨i, s, hs, rfl⟩ | ⟨i, j, hij, s, t, hs, ht, rfl⟩)
    · exact Or.inl ⟨i, s, hs, fun H ↦ by simp only [LinearMap.smul_apply, smul_eq_mul, he]⟩
    · exact Or.inr ⟨i, j, hij, s, t, hs, ht, fun H ↦ by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he]⟩

end Langlands.RealCoveringGroups
