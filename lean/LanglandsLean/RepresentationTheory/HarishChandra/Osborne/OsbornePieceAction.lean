import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsbornePiece

/-! # The action on one homogeneous term -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g)

/-- Vanishing in degree $n$ is precisely membership of the denominator.

Blueprint: harish_chandra.osborne_piece_action
-/
theorem piece_zero (n : ℕ) (v : filtration σ W n) :
    piece σ W i n v = 0 ↔ v.val ∈ lower σ W i n := by
  unfold piece
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (∀ m, (if n = m then v.val else 0) ∈ lower σ W i m) ↔ _
  refine ⟨fun h ↦ by simpa using h n,fun hv m ↦ ?_⟩
  split
  · rename_i he
    exact he ▸ hv
  exact Submodule.zero_mem _

/-- Applying a symbol to a homogeneous term gives the class of the Lie
action in the next degree.

Blueprint: harish_chandra.osborne_piece_action
-/
theorem symbol_piece (X : g) (n : ℕ) (v : filtration σ W n) :
    symbol σ W i X (piece σ W i n v) =
      piece σ W i (n+1) ⟨σ X v.val,act_mem σ W X v.property⟩ := by
  unfold piece
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  apply congrArg (denominator σ W i).mkQ
  refine Subtype.ext (funext fun m ↦ ?_)
  cases m with
  | zero =>
    change (0 : V) = if n+1 = 0 then σ X v.val else 0
    simp
  | succ m =>
    change σ X (if n = m then v.val else 0) = if n+1 = m+1 then σ X v.val else 0
    by_cases he : n = m <;> simp [he]

/-- Finite sums in a fixed degree.

Blueprint: harish_chandra.osborne_piece_action
-/
theorem piece_sum {ι : Type*} [Fintype ι] (n : ℕ) (v : ι → V)
    (h : ∀ j, v j ∈ filtration σ W n) :
    ∃ hv : ∑ j, v j ∈ filtration σ W n,
      piece σ W i n ⟨∑ j, v j,hv⟩ = ∑ j, piece σ W i n ⟨v j,h j⟩ := by
  refine ⟨Submodule.sum_mem _ (fun j _ ↦ h j),?_⟩
  rw [← map_sum]
  exact congrArg (piece σ W i n) (Subtype.ext (by simp))

end Langlands.HarishChandra.Osborne
