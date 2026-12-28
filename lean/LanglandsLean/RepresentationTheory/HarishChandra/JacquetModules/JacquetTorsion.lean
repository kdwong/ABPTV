import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Torsion functionals for a minimal nilradical -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The nilradical torsion part of the full dual.

Blueprint: harish_chandra.jacquet_torsion
-/
def torsion (N : Set (End ℂ V)) : Submodule ℂ (Dual ℂ V) where
  carrier := {f | ∃ k, ∀ v ∈ power N k, f v = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨max n m, fun v hv ↦ ?_⟩
    rw [LinearMap.add_apply, hn _ (antitone N (le_max_left _ _) hv),
      hm _ (antitone N (le_max_right _ _) hv), add_zero]
  smul_mem' := by
    rintro c f ⟨n,hn⟩
    exact ⟨n, fun v hv ↦ by rw [LinearMap.smul_apply, hn v hv, smul_zero]⟩

/-- A single power must suffice for all vectors.

Blueprint: harish_chandra.jacquet_torsion
-/
theorem mem_torsion {N : Set (End ℂ V)} {f : Dual ℂ V} :
    f ∈ torsion N ↔ ∃ k, ∀ v ∈ power N k, f v = 0 := Iff.rfl

variable {N M : Set (End ℂ V)}
  (hs : ∀ Y ∈ M, ∀ v ∈ power N 1, Y v ∈ power N 1)

include hs

/-- In the coinvariants by N all products containing a factor from N vanish.

Blueprint: harish_chandra.jacquet_torsion
-/
theorem power_union (k : ℕ) :
    power (N ∪ M) k ≤ power N 1 ⊔ power M k := by
  induction k with
  | zero => simp only [power, sup_top_eq, le_refl]
  | succ k ih =>
    refine power_le fun Y hY v hv ↦ ?_
    rcases hY with hn | hm
    · exact Submodule.mem_sup_left (apply_mem hn (n := 0) (by rw [power]; exact Submodule.mem_top))
    · obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (ih hv)
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_, hs Y hm x hx, _, apply_mem hm hy, rfl⟩

/-- Separation for the Levi quotient supplies sufficiently many minimal
Jacquet functionals.

Blueprint: harish_chandra.jacquet_torsion
-/
theorem torsion_separates
    (h : ∀ v, (∀ k, v ∈ power N 1 ⊔ power M k) → v ∈ power N 1)
    (v : V) (hv : ∀ f ∈ torsion (N ∪ M), (∀ w ∈ power N 1, f w = 0) → f v = 0) :
    v ∈ power N 1 := by
  refine h v fun k ↦ ?_
  by_contra hn
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hz (w : V) (hw : w ∈ power N 1 ⊔ power M k) : f w = 0 := by
    have hm : f w ∈ (power N 1 ⊔ power M k).map f := ⟨w,hw,rfl⟩
    rwa [he, Submodule.mem_bot] at hm
  exact hf (hv f ⟨k, fun x hx ↦ hz x (power_union hs k hx)⟩
    fun x hx ↦ hz x (Submodule.mem_sup_left hx))

end Langlands.HarishChandra.Jacquet
