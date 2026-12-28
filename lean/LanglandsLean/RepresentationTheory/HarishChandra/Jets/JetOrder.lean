import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Abel

/-! # Derivatives of bounded order and scalar multipliers -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jet

variable {L U : Type*} [AddCommGroup U] [Module ℂ U]
  (S : L → End ℂ U) (q : U)

/-- The subspace of derivatives of order strictly below the index.

Blueprint: harish_chandra.jet_order
-/
def order : ℕ → Submodule ℂ U
  | 0 => ⊥
  | n+1 => ℂ ∙ q ⊔ ⨆ X, (order n).map (S X)

/-- The filtration by the order of derivatives is increasing.

Blueprint: harish_chandra.jet_order
-/
theorem order_mono : Monotone (order S q) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    conv_lhs => rw [order]
    conv_rhs => rw [order]
    exact sup_le_sup_left (iSup_mono fun _ ↦ Submodule.map_mono ih) _

/-- The initial functional has order zero.

Blueprint: harish_chandra.jet_order
-/
theorem mem_order (n : ℕ) : q ∈ order S q (n+1) := by
  rw [order]
  exact (le_sup_left : ℂ ∙ q ≤ _ ⊔ ⨆ X, (order S q n).map (S X))
    (Submodule.mem_span_singleton_self _)

/-- One derivative raises the order by at most one.

Blueprint: harish_chandra.jet_order
-/
theorem apply_mem (X : L) {n : ℕ} {u : U} (hu : u ∈ order S q n) :
    S X u ∈ order S q (n+1) := by
  rw [order]
  exact (le_sup_of_le_right (le_iSup (fun Z ↦ (order S q n).map (S Z)) X)) ⟨u,hu,rfl⟩

/-- Testing the generators of the next term.

Blueprint: harish_chandra.jet_order
-/
theorem order_le {n : ℕ} {D : Submodule ℂ U} (h : q ∈ D)
    (hs : ∀ X u, u ∈ order S q n → S X u ∈ D) : order S q (n+1) ≤ D := by
  rw [order]
  exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)) (iSup_le fun X ↦
    Submodule.map_le_iff_le_comap.mpr fun u hu ↦ hs X u hu)

/-- Scalar multipliers at the initial functional are scalar on
the associated graded space, provided their subspace is invariant
under commutation with the derivatives.

Blueprint: harish_chandra.jet_order
-/
theorem scalar_on_order (R : Submodule ℂ (End ℂ U))
    (hs : ∀ A ∈ R, ∃ c : ℂ, A q = c • q) (hd : ∀ A ∈ R, ∀ X, A * S X - S X * A ∈ R)
    (n : ℕ) {A : End ℂ U} (ha : A ∈ R) {c : ℂ} (hc : A q = c • q) :
    ∀ u ∈ order S q (n+1), A u - c • u ∈ order S q n := by
  induction n generalizing A c with
  | zero =>
    apply (show order S q 1 ≤ (order S q 0).comap (A - c • 1) from ?_)
    apply order_le
    · rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply]
      rw [hc,sub_self]
      exact Submodule.zero_mem _
    · intro X u hu
      obtain rfl : u = 0 := hu
      rw [map_zero]
      exact Submodule.zero_mem _
  | succ n ih =>
    apply (show order S q (n+2) ≤ (order S q (n+1)).comap (A - c • 1) from ?_)
    apply order_le
    · rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply]
      rw [hc,sub_self]
      exact Submodule.zero_mem _
    · intro X u hu
      let B := A * S X - S X * A
      have hb : B ∈ R := hd _ ha _
      obtain ⟨b,he⟩ := hs _ hb
      rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply]
      have eq : A (S X u) - c • S X u =
          S X (A u - c • u) + (B u - b • u) + b • u := by
        simp only [B,map_sub,map_smul,LinearMap.sub_apply,End.mul_apply]
        abel
      rw [eq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (apply_mem _ _ _ (ih ha hc u hu))
        (order_mono _ _ (Nat.le_succ n) (ih hb he u hu))) (Submodule.smul_mem _ _ hu)

end Langlands.HarishChandra.Jet
