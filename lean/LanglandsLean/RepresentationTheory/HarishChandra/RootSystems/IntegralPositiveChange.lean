import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SelectEigenspace
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart

/-! # Replacement of a real grading by an integral grading -/

noncomputable section

open Module LieAlgebra
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Parabolic

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1450000 in
/-- The positive part is determined by the signs on a spanning family.

Blueprint: harish_chandra.integral_positive_change
-/
theorem integral_positive_change (H T : g)
    (h : ⊤ ≤ Submodule.span ℂ {X : g | ∃ r : ℝ, ∃ n : ℤ, (0 < r ↔ 0 < n) ∧
      ⁅H,X⁆ = (r : ℂ) • X ∧ ⁅T,X⁆ = (n : ℂ) • X}) :
    positivePart T = positivePart H ∧
    ∀ X : g, X ≠ 0 → ∀ r : ℝ, 0 < r → ⁅T,X⁆ = (r : ℂ) • X →
      ∃ n : ℕ, 0 < n ∧ (r : ℂ) = (n : ℂ) := by
  let P := fun (X : g) (z : ℂ) ↦ ∃ r : ℝ, ∃ n : ℤ, (0 < r ↔ 0 < n) ∧
    ⁅H,X⁆ = (r : ℂ) • X ∧ z = (n : ℂ)
  have hp : ⊤ ≤ Submodule.span ℂ {X : g | ∃ z, P X z ∧ ad ℂ g T X = z • X} := by
    refine le_trans h (Submodule.span_mono ?_)
    rintro X ⟨r,n,hr,he,hf⟩
    exact ⟨_,⟨r,n,hr,he,rfl⟩,hf⟩
  have hn {r : ℝ} (hr : 0 < r) {n : ℤ} (he : (r : ℂ) = (n : ℂ)) : 0 < n := by
    have he' := congrArg Complex.re he
    rw [Complex.ofReal_re,Complex.intCast_re] at he'
    exact Int.cast_pos.mp (he' ▸ hr : (0 : ℝ) < n)
  refine ⟨le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_),?_⟩
  · rintro X ⟨r,hr,he⟩
    refine select_eigenspace _ P hp (r : ℂ) (positivePart H) ?_ (End.mem_eigenspace_iff.mpr he)
    rintro Y ⟨s,n,h₁,h₂,h₃⟩ _
    exact Submodule.subset_span ⟨s,h₁.mpr (hn hr h₃),h₂⟩
  · rintro X ⟨r,hr,he⟩
    let Q := fun (X : g) (z : ℂ) ↦ ∃ s : ℝ, ∃ n : ℤ, (0 < s ↔ 0 < n) ∧
      ⁅T,X⁆ = (n : ℂ) • X ∧ z = (s : ℂ)
    have hq : ⊤ ≤ Submodule.span ℂ {X : g | ∃ z, Q X z ∧ ad ℂ g H X = z • X} := by
      refine le_trans h (Submodule.span_mono ?_)
      rintro Y ⟨s,n,hs,he,hf⟩
      exact ⟨_,⟨s,n,hs,hf,rfl⟩,he⟩
    refine select_eigenspace _ Q hq (r : ℂ) (positivePart T) ?_ (End.mem_eigenspace_iff.mpr he)
    rintro Y ⟨s,n,h₁,h₂,h₃⟩ _
    have hs := h₁.mp ((Complex.ofReal_injective h₃) ▸ hr)
    exact Submodule.subset_span ⟨(n : ℝ),Int.cast_pos.mpr hs,by rw [Complex.ofReal_intCast,h₂]⟩
  intro X hx r hr he
  by_contra! hf
  apply hx
  change X ∈ (⊥ : Submodule ℂ g)
  refine select_eigenspace _ P hp (r : ℂ) ⊥ ?_ (End.mem_eigenspace_iff.mpr he)
  rintro Y ⟨s,n,_,_,h₃⟩ _
  have h₄ := hn hr h₃
  exact (hf n.toNat (by omega) (by
    rw [h₃,← Int.cast_natCast,Int.toNat_of_nonneg h₄.le])).elim

end Langlands.HarishChandra.Parabolic
