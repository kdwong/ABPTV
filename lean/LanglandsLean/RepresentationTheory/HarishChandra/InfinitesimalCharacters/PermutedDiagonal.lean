import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.CovariantMatrix

/-! # Permuted central elements as diagonal entries -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [Fintype ι] [DecidableEq ι] {P : HarishChandraPair K g}

/-- A finite stable family of central elements need not be fixed pointwise.

Blueprint: harish_chandra.permuted_diagonal
-/
theorem covariant_permuted (Z : ι → g)
    (hc : ∀ j, Z j ∈ center ℂ g) (hk : ∀ k, ∃ e : ι ≃ ι, ∀ j, P.adjoint k (Z j) = Z (e j)) :
    IsCovariant P (diagonal Z) := by
  constructor
  · intro k
    obtain ⟨e,he⟩ := hk k
    let U : Matrix ι ι ℂ := Matrix.of fun i j ↦ if j = e i then 1 else 0
    let B : Matrix ι ι ℂ := Matrix.of fun i j ↦ if i = e j then 1 else 0
    refine ⟨U,B,?_,?_,?_⟩
    · ext i j
      simp [Matrix.mul_apply,U,B,Matrix.one_apply,eq_comm]
    · ext i j
      have h (i j) : i = e j ↔ j = e.symm i := by rw [Equiv.eq_symm_apply,eq_comm]
      simp [Matrix.mul_apply,U,B,h,Matrix.one_apply,eq_comm]
    intro i j
    have h : (∑ p, ∑ q, (U i p * B q j) • diagonal Z p q) = diagonal Z (e i) (e j) := by
      simp [U,B,mul_ite,ite_smul]
    rw [h]
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq,diagonal_apply_eq,he]
    rw [diagonal_apply_ne _ hij,diagonal_apply_ne _ (e.injective.ne hij),map_zero]
  intro X
  refine ⟨0,fun j k ↦ ?_⟩
  by_cases hj : j = k
  · subst k
    simpa using (show ⁅X,Z j⁆ = 0 from hc j X)
  simp [diagonal_apply,hj]

end Langlands.HarishChandra.Osborne
