import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneSeries

/-! # Commuting symbols and vanishing directions -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g)

/-- The degree-one symbols commute on the graded quotient.

Blueprint: harish_chandra.osborne_symbols
-/
theorem symbol_commute (X Y : g) :
    symbol σ W i X * symbol σ W i Y = symbol σ W i Y * symbol σ W i X := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨v,rfl⟩ := (denominator σ W i).mkQ_surjective z
  change (denominator σ W i).mkQ (liftAction σ W X (liftAction σ W Y v)) =
    (denominator σ W i).mkQ (liftAction σ W Y (liftAction σ W X v))
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro n
  cases n with
  | zero => exact (lower σ W i 0).sub_mem (Submodule.zero_mem _) (Submodule.zero_mem _)
  | succ n =>
    cases n with
    | zero =>
      change σ X 0 - σ Y 0 ∈ lower σ W i 1
      rw [map_zero,map_zero,sub_zero]
      exact Submodule.zero_mem _
    | succ n =>
      have hh := previous σ W i (n+1) (act_mem σ W ⁅X,Y⁆ (v.property n))
      rw [σ.map_lie] at hh
      exact hh

/-- The symbols of the subalgebra are zero.

Blueprint: harish_chandra.osborne_symbols
-/
theorem symbol_nil (Y : u) : symbol σ W i (i Y) = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨v,rfl⟩ := (denominator σ W i).mkQ_surjective z
  change (denominator σ W i).mkQ (liftAction σ W (i Y) v) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro n
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ n => exact nil_mem σ W i Y (v.property n)

/-- Every operator stabilizing the generating space has zero symbol.

Blueprint: harish_chandra.osborne_symbols
-/
theorem symbol_stable (Z : g) (h : W ≤ W.comap (σ Z)) : symbol σ W i Z = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨v,rfl⟩ := (denominator σ W i).mkQ_surjective z
  change (denominator σ W i).mkQ (liftAction σ W Z v) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro n
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ n => exact previous σ W i n (kill_lower σ W Z h n (v.property n))

end Langlands.HarishChandra.Osborne
