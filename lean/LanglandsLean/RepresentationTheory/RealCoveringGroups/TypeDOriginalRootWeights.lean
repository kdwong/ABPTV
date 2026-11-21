import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeDMatrixRootSystem

/-! # Root evaluations in paired even orthogonal coordinates -/

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal LieModule Module
open Langlands.ClassicalAndExceptionalGroups Langlands.RootData

namespace Langlands.RealCoveringGroups

attribute [local instance] isCartanSubalgebra_typeDDiagonalCartan
  isTriangularizable_typeDDiagonalCartan LieRing.ofAssociativeRing

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- In the original paired coordinates the existing root evaluations are
exactly the signed sums on distinct coordinates.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem typeD_pairedRootWeights_iff
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    {r : ℕ} [IsKilling ℝ (typeD (Fin r) ℝ)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (x : a ≃ₗ[ℝ] (Fin r → ℝ)) :
    let a₀ : LieSubalgebra ℝ (typeD (Fin r) ℝ) := typeDDiagonalCartan
    ∀ (u : a.root ≃ a₀.root),
      (∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeDDiagonalLinearEquiv (-(x H)))) →
      ∀ w : a → ℝ,
        (∃ α : a.root, ∀ H, α.1 H = w H) ↔
          ∃ (i j : Fin r), i ≠ j ∧ ∃ (s t : ℝ), (s = 1 ∨ s = -1) ∧
            (t = 1 ∨ t = -1) ∧ ∀ H, w H = s * x H i + t * x H j := by
  classical
  intro a₀ u hu w
  let P := IsKilling.rootSystem a₀
  let e := typeDDiagonalDualBasis (ι := Fin r)
  have he (i : Fin r) (H : a) : e i (typeDDiagonalLinearEquiv (-(x H))) = -(x H i) := by
    rw [typeDDiagonalDualBasis_apply]
    exact Matrix.diagonal_apply_eq _ _
  have hset : Set.range P.root = rootSetD e := range_root_typeDDiagonalCartan
  have hsign (z : ℝ) (hz : z = 1 ∨ z = -1) : -z = 1 ∨ -z = -1 := by
    rcases hz with rfl | rfl <;> simp
  constructor
  · rintro ⟨α, hα⟩
    have h : P.root (u α) ∈ rootSetD e := hset ▸ Set.mem_range_self (u α)
    obtain ⟨i, j, hij, s, t, hs, ht, h⟩ := h
    refine ⟨i, j, hij, -s, -t, hsign s hs, hsign t ht, fun H ↦ ?_⟩
    rw [← hα, hu]
    change P.root (u α) (typeDDiagonalLinearEquiv (-(x H))) = _
    rw [h]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [he i H, he j H, mul_neg, mul_neg, neg_mul, neg_mul]
  · rintro ⟨i, j, hij, s, t, hs, ht, h⟩
    have hm : (-s) • e i + (-t) • e j ∈ Set.range P.root := by
      rw [hset]
      exact ⟨i, j, hij, -s, -t, hsign s hs, hsign t ht, rfl⟩
    obtain ⟨β, hβ⟩ := hm
    refine ⟨u.symm β, fun H ↦ ?_⟩
    rw [hu, u.apply_symm_apply, h]
    change P.root β (typeDDiagonalLinearEquiv (-(x H))) = _
    rw [hβ]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [he i H, he j H]
    ring

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
/-- The roots in the dual basis of the given split Cartan coordinates
form the standard type D root set.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_rootSetD_of_typeD_pairedRootWeights
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    {r : ℕ} [IsKilling ℝ (typeD (Fin r) ℝ)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (x : a ≃ₗ[ℝ] (Fin r → ℝ)) :
    let a₀ : LieSubalgebra ℝ (typeD (Fin r) ℝ) := typeDDiagonalCartan
    ∀ (u : a.root ≃ a₀.root),
      (∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeDDiagonalLinearEquiv (-(x H)))) →
      ∃ e : Basis (Fin r) ℝ (Dual ℝ a), (∀ i H, e i H = x H i) ∧
        Set.range (IsKilling.rootSystem a).root = rootSetD e := by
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
  change w ∈ Set.range P.root ↔ w ∈ rootSetD e
  rw [hw, typeD_pairedRootWeights_iff a x u hu]
  constructor
  · rintro ⟨i, j, hij, s, t, hs, ht, h⟩
    exact ⟨i, j, hij, s, t, hs, ht, LinearMap.ext (fun H ↦ by
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he] using h H)⟩
  · rintro ⟨i, j, hij, s, t, hs, ht, rfl⟩
    exact ⟨i, j, hij, s, t, hs, ht, fun H ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he]⟩

end Langlands.RealCoveringGroups
