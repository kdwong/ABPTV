import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Powers of the nilradical on a module -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable (N : Set (End ℂ V))

/-- The degree n subspace for the action of the augmentation ideal.

Blueprint: harish_chandra.jacquet_power
-/
def power : ℕ → Submodule ℂ V
  | 0 => ⊤
  | n+1 => ⨆ Y : N, (power n).map Y.val

variable {N}

/-- Action by a nilradical element raises the filtration index.

Blueprint: harish_chandra.jacquet_power
-/
theorem apply_mem {Y : End ℂ V} (hY : Y ∈ N) {n : ℕ} {v : V} (hv : v ∈ power N n) :
    Y v ∈ power N (n+1) := by
  rw [power]
  exact (le_iSup (fun Z : N ↦ (power N n).map Z.val) (⟨Y,hY⟩ : N))
    (show Y v ∈ (power N n).map Y from ⟨v,hv,rfl⟩)

/-- Testing containment on the individual images suffices.

Blueprint: harish_chandra.jacquet_power
-/
theorem power_le {n : ℕ} {U : Submodule ℂ V}
    (h : ∀ Y ∈ N, ∀ v ∈ power N n, Y v ∈ U) : power N (n+1) ≤ U := by
  rw [power]
  exact iSup_le fun Y ↦ Submodule.map_le_iff_le_comap.mpr (h _ Y.property)

/-- The filtration is decreasing.

Blueprint: harish_chandra.jacquet_power
-/
theorem antitone (N : Set (End ℂ V)) : Antitone (power N) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact le_top
  | succ n ih => exact power_le fun _ hY _ hv ↦ apply_mem hY (ih hv)

private theorem span_apply {Y : End ℂ V} (hY : Y ∈ Submodule.span ℂ N)
    {n : ℕ} {v : V} (hv : v ∈ power N n) : Y v ∈ power N (n+1) := by
  induction hY using Submodule.span_induction with
  | mem _ h => exact apply_mem h hv
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => exact Submodule.smul_mem _ c ha

/-- Inclusion after taking spans suffices in each degree.

Blueprint: harish_chandra.jacquet_power
-/
theorem power_mono_span {M : Set (End ℂ V)} (h : Submodule.span ℂ M ≤ Submodule.span ℂ N)
    (n : ℕ) : power M n ≤ power N n := by
  induction n with
  | zero => rw [power, power]
  | succ n ih => exact power_le fun _ hy _ hv ↦ span_apply (h (Submodule.subset_span hy)) (ih hv)

/-- In particular a spanning family of root vectors suffices.

Blueprint: harish_chandra.jacquet_power
-/
theorem power_eq_of_span {M : Set (End ℂ V)} (h : Submodule.span ℂ M = Submodule.span ℂ N) :
    power M = power N :=
  funext fun n ↦ le_antisymm (power_mono_span h.le n) (power_mono_span h.ge n)

/-- Every operator normalizing the span preserves the filtration.

Blueprint: harish_chandra.jacquet_power
-/
theorem stable (A : End ℂ V)
    (hA : ∀ Y ∈ N, A * Y - Y * A ∈ Submodule.span ℂ N)
    (n : ℕ) : power N n ≤ (power N n).comap A := by
  induction n with
  | zero => rw [power]; exact fun _ _ ↦ Submodule.mem_top
  | succ n ih =>
    refine power_le fun Y hY v hv ↦ ?_
    change A (Y v) ∈ power N (n+1)
    have hs : A (Y v) - Y (A v) ∈ power N (n+1) := span_apply (hA Y hY) hv
    exact ((power N (n+1)).sub_mem_iff_left (apply_mem hY (ih hv))).mp hs

end Langlands.HarishChandra.Jacquet
