import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsbornePieceAction
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.QuadraticEigenform

/-! # Leading term of a quadratic product in the degree filtration -/

noncomputable section

open Module Langlands.HarishChandra.Casimir

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g)

/-- Scalar terms disappear in the highest degree.

Blueprint: harish_chandra.quadratic_symbol
-/
theorem quadratic_piece (X : g) (L : List ℝ) (v : W) :
    ∃ h : quadraticProduct (σ X) L v.val ∈ filtration σ W (L.length * 2),
      piece σ W i (L.length * 2) ⟨_,h⟩ =
        (symbol σ W i X ^ (L.length * 2)) (piece σ W i 0 ⟨v.val,v.property⟩) := by
  induction L with
  | nil => exact ⟨v.property,rfl⟩
  | cons r L ih =>
    obtain ⟨hv,he⟩ := ih
    let n := L.length * 2
    let x := quadraticProduct (σ X) L v.val
    have ha : σ X (σ X x) ∈ filtration σ W (n+2) := act_mem σ W X (act_mem σ W X hv)
    have hb : (algebraMap ℝ ℂ r) • x ∈ lower σ W i (n+2) :=
      previous σ W i (n+1) (filtration_mono σ W n.le_succ ((filtration σ W n).smul_mem _ hv))
    have hc := lower_le σ W i _ hb
    rw [List.length_cons,Nat.succ_mul,quadraticProduct_cons]
    refine ⟨(filtration σ W _).add_mem ha hc,?_⟩
    change piece σ W i (n+2) (⟨_,ha⟩ + ⟨_,hc⟩) =
      (symbol σ W i X ^ (n+2)) (piece σ W i 0 ⟨v.val,v.property⟩)
    rw [map_add,(piece_zero σ W i _ ⟨_,hc⟩).mpr hb,add_zero,
      pow_succ',pow_succ',End.mul_apply,End.mul_apply,← he,symbol_piece,symbol_piece]

end Langlands.HarishChandra.Osborne
