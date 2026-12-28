import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneStabilization
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # A triangular grading and the degree filtration -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V] (σ : g →ₗ⁅ℂ⁆ End ℂ V)
  (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g) (D : End ℂ V)

set_option quotPrecheck false
local notation "L₋" => (⨆ c : ℂ, ⨆ (_ : c.re ≤ 0), D.eigenspace c)
local notation "Z₀" => (⨆ c : ℂ, ⨆ (_ : c ≠ 0), D.eigenspace c)

/-- A homogeneous operator decreases the upper bound by its weight,
and one of strictly negative weight misses the zero eigenspace.

Blueprint: harish_chandra.triangular_degrees
-/
theorem weight_image (T : End ℂ V) {c : ℂ} (he : ∀ v, D (T v) - T (D v) = c • T v)
    (hc : c.re ≤ 0) :
    L₋ ≤ (L₋).comap T ∧ (c.re < 0 → L₋ ≤ (Z₀).comap T) := by
  have h (z : ℂ) : D.eigenspace z ≤ (D.eigenspace (c+z)).comap T := by
    intro v hv
    apply End.mem_eigenspace_iff.mpr
    rw [sub_eq_iff_eq_add.mp (he v),End.mem_eigenspace_iff.mp hv,map_smul,add_smul]
  constructor
  · refine iSup_le fun z ↦ iSup_le fun hz ↦ (h z).trans (Submodule.comap_mono ?_)
    exact le_iSup_of_le (c+z) (le_iSup_of_le (show (c+z).re ≤ 0 by
      rw [Complex.add_re]; exact add_nonpos hc hz) le_rfl)
  intro hc'
  refine iSup_le fun z ↦ iSup_le fun hz ↦ (h z).trans (Submodule.comap_mono ?_)
  have hn : (c+z).re < 0 := by rw [Complex.add_re]; exact add_neg_of_neg_of_nonpos hc' hz
  have hz' : c+z ≠ 0 := fun e ↦ (lt_irrefl (0 : ℝ)) (by simpa only [e,Complex.zero_re] using hn)
  exact le_iSup_of_le (c+z) (le_iSup_of_le hz' le_rfl)

private theorem apply_span (L : Submodule ℂ V) (v : V) {S : Set g}
    (hs : ∀ X ∈ S, σ X v ∈ L) (X : g) (hX : X ∈ Submodule.span ℂ S) : σ X v ∈ L := by
  induction hX using Submodule.span_induction with
  | mem X hX => exact hs X hX
  | zero => rw [map_zero,LinearMap.zero_apply]; exact L.zero_mem
  | add X Y _ _ hx hy => rw [map_add,LinearMap.add_apply]; exact L.add_mem hx hy
  | smul c X _ hx => rw [map_smul,LinearMap.smul_apply]; exact L.smul_mem _ hx

/-- In a triangular decomposition each degree has nonpositive weights,
and the high degrees contribute no new vectors modulo nonzero weights.

Blueprint: harish_chandra.triangular_degrees
-/
theorem triangular_degrees (hw : ∀ v ∈ W, D v = 0)
    (hg : ∀ X : g, X ∈ Submodule.span ℂ {Y | W ≤ W.comap (σ Y) ∨
      ∃ c : ℂ, c.re ≤ 0 ∧ ∀ v, D (σ Y v) - σ Y (D v) = c • σ Y v})
    (hu : ∀ X, i X ∈ Submodule.span ℂ {Y | ∃ c : ℂ, c.re < 0 ∧
      ∀ v, D (σ Y v) - σ Y (D v) = c • σ Y v})
    {N : ℕ} (hN : filtration σ W N ≤ lower σ W i N) (n : ℕ) :
    filtration σ W n ≤ L₋ ∧ filtration σ W n ≤ filtration σ W N ⊔ Z₀ := by
  have h (k : ℕ) : filtration σ W k ≤ L₋ := by
    induction k with
    | zero =>
      refine le_iSup_of_le 0 (le_iSup_of_le (show (0 : ℂ).re ≤ 0 from le_rfl) ?_)
      exact fun v hv ↦ End.mem_eigenspace_iff.mpr ((hw v hv).trans (zero_smul ℂ _).symm)
    | succ k ih =>
      refine filtration_le σ W ih fun X v hv ↦ apply_span σ _ v ?_ X (hg X)
      rintro Y (hY | ⟨c,hc,he⟩)
      · exact ih (kill_lower σ W Y hY k hv)
      exact (weight_image D _ he hc).1 (ih hv)
  refine ⟨h n,?_⟩
  rcases le_total n N with hn | hn
  · exact le_sup_of_le_left (filtration_mono σ W hn)
  induction n, hn using Nat.le_induction with
  | base => exact le_sup_left
  | succ k hk ih =>
    refine (stabilization σ W i hN (hk.trans k.le_succ)).trans ?_
    rw [lower]
    refine sup_le ih (iSup_le fun X ↦ le_sup_of_le_right
      (Submodule.map_le_iff_le_comap.mpr fun v hv ↦ apply_span σ Z₀ v ?_ (i X) (hu X)))
    rintro Y ⟨c,hc,he⟩
    exact (weight_image D _ he hc.le).2 hc (h k hv)

end Langlands.HarishChandra.Osborne
