import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneFiltration
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The first degree of the action on the filtration -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g)

/-- The degree filtration is increasing.

Blueprint: harish_chandra.osborne_degree
-/
theorem filtration_mono : Monotone (filtration σ W) :=
  monotone_nat_of_le_succ fun n ↦ by rw [filtration]; exact le_sup_left

/-- To bound the next degree, bound the current degree and its Lie translates.

Blueprint: harish_chandra.osborne_degree
-/
theorem filtration_le {n : ℕ} {L : Submodule ℂ V} (hn : filtration σ W n ≤ L)
    (h : ∀ X, ∀ v ∈ filtration σ W n, σ X v ∈ L) : filtration σ W (n+1) ≤ L := by
  rw [filtration]
  exact sup_le hn (iSup_le fun X ↦ Submodule.map_le_iff_le_comap.mpr (h X))

/-- Lie operators have degree at most one.

Blueprint: harish_chandra.osborne_degree
-/
theorem act_mem (X : g) {n : ℕ} {v : V} (hv : v ∈ filtration σ W n) :
    σ X v ∈ filtration σ W (n+1) := by
  rw [filtration]
  exact Submodule.mem_sup_right ((le_iSup (fun Y ↦ (filtration σ W n).map (σ Y)) X)
    (show σ X v ∈ (filtration σ W n).map (σ X) from ⟨v,hv,rfl⟩))

/-- The denominator in degree $n$ lies in $F_n$.

Blueprint: harish_chandra.osborne_degree
-/
theorem lower_le (n : ℕ) : lower σ W i n ≤ filtration σ W n := by
  cases n with
  | zero => rw [lower]; exact bot_le
  | succ n =>
    rw [lower]
    exact sup_le (filtration_mono σ W n.le_succ) (iSup_le fun Y ↦
      Submodule.map_le_iff_le_comap.mpr fun _ hv ↦ act_mem σ W (i Y) hv)

/-- The denominator contains the preceding degree.

Blueprint: harish_chandra.osborne_degree
-/
theorem previous (n : ℕ) : filtration σ W n ≤ lower σ W i (n+1) := by
  rw [lower]
  exact le_sup_left

/-- The symbols of the subalgebra vanish in these quotients.

Blueprint: harish_chandra.osborne_degree
-/
theorem nil_mem (Y : u) {n : ℕ} {v : V} (hv : v ∈ filtration σ W n) :
    σ (i Y) v ∈ lower σ W i (n+1) := by
  rw [lower]
  exact Submodule.mem_sup_right ((le_iSup (fun Z ↦ (filtration σ W n).map (σ (i Z))) Y)
    (show σ (i Y) v ∈ (filtration σ W n).map (σ (i Y)) from ⟨v,hv,rfl⟩))

/-- The Lie action takes denominators to denominators in the next degree.

Blueprint: harish_chandra.osborne_degree
-/
theorem act_lower (X : g) (n : ℕ) :
    lower σ W i n ≤ (lower σ W i (n+1)).comap (σ X) := by
  cases n with
  | zero => rw [lower]; exact bot_le
  | succ n =>
    rw [lower]
    refine sup_le (fun _ hv ↦ previous σ W i _ (act_mem σ W X hv))
      (iSup_le fun Y ↦ Submodule.map_le_iff_le_comap.mpr fun v hv ↦ ?_)
    have he : σ X (σ (i Y) v) = σ ⁅X,i Y⁆ v + σ (i Y) (σ X v) := by
      rw [σ.map_lie]
      exact (sub_add_cancel _ _).symm
    change σ X (σ (i Y) v) ∈ lower σ W i (n+1+1)
    rw [he]
    exact Submodule.add_mem _ (previous σ W i _ (act_mem σ W _ hv))
      (nil_mem σ W i Y (act_mem σ W X hv))

/-- A Lie operator preserving the generating space has degree zero.

Blueprint: harish_chandra.osborne_degree
-/
theorem kill_lower (Z : g) (h : W ≤ W.comap (σ Z)) (n : ℕ) :
    filtration σ W n ≤ (filtration σ W n).comap (σ Z) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine filtration_le σ W (fun _ hv ↦ filtration_mono σ W n.le_succ (ih hv))
      (fun X v hv ↦ ?_)
    have he : σ Z (σ X v) = σ ⁅Z,X⁆ v + σ X (σ Z v) := by
      rw [σ.map_lie]
      exact (sub_add_cancel _ _).symm
    change σ Z (σ X v) ∈ filtration σ W (n+1)
    rw [he]
    exact Submodule.add_mem _ (act_mem σ W _ hv) (act_mem σ W X (ih hv))

/-- Finite-dimensionality in every degree.

Blueprint: harish_chandra.osborne_degree
-/
theorem filtration_finite [Module.Finite ℂ g] [Module.Finite ℂ W] (n : ℕ) :
    Module.Finite ℂ (filtration σ W n) := by
  induction n with
  | zero => rw [filtration]; infer_instance
  | succ n ih =>
    let B := Module.finBasis ℂ g
    let T := filtration σ W n ⊔ ⨆ j, (filtration σ W n).map (σ (B j))
    have : Module.Finite ℂ T := by unfold T; infer_instance
    have ht : filtration σ W (n+1) ≤ T := by
      refine filtration_le σ W le_sup_left fun X v hv ↦ ?_
      have hx : X ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq]; exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨j,rfl⟩ := hY
        exact Submodule.mem_sup_right ((le_iSup (fun j ↦ (filtration σ W n).map (σ (B j))) j)
          (show σ (B j) v ∈ (filtration σ W n).map (σ (B j)) from ⟨v,hv,rfl⟩))
      | zero => rw [map_zero,LinearMap.zero_apply]; exact T.zero_mem
      | add X Y _ _ hu hv => rw [map_add,LinearMap.add_apply]; exact T.add_mem hu hv
      | smul c X _ hu => rw [map_smul,LinearMap.smul_apply]; exact T.smul_mem c hu
    exact Module.Finite.of_injective (Submodule.inclusion ht) (Submodule.inclusion_injective ht)

end Langlands.HarishChandra.Osborne
