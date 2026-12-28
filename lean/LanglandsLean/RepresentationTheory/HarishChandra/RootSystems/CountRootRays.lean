import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation

/-! # Weighted multiplicities on a restricted root ray -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y I : Type*} [Fintype ι] [Fintype I]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {b : R.Base}

set_option maxHeartbeats 1200000 in
/-- Each root on the ray contributes its scalar, counted with multiplicity.

Blueprint: unitary_shimura.count_root_rays
-/
theorem count_root_rays {δ : Dual ℝ X} (hδ : ∀ j ∈ b.support, 0 < δ (R.root j))
    (α : I → ι) (c : I → ℝ) (hα : ∀ i, b.IsPos (α i)) (hc : ∀ i, 0 < c i)
    (D : Finset ℝ) (hd : ∀ i, c i ∈ D) {k : ι} (hk : b.IsPos k) :
    (∑ i, if α i = k then c i else 0) =
      ∑ d ∈ D, d * (Fintype.card {i // c i • R.root (α i) = d • R.root k} : ℝ) := by
  have he (i) (d : ℝ) : c i • R.root (α i) = d • R.root k ↔ α i = k ∧ c i = d := by
    refine ⟨fun h ↦ ?_,fun ⟨h₁,h₂⟩ ↦ by rw [h₁,h₂]⟩
    have hl : ¬ LinearIndependent ℝ ![R.root (α i), R.root k] := by
      intro hi
      apply (linearIndependent_fin2.mp hi).2 ((c i)⁻¹ * d)
      change _ • R.root k = R.root (α i)
      rw [mul_smul,← h,inv_smul_smul₀ (hc i).ne']
    rcases IsReduced.eq_or_eq_neg (P := R) _ _ hl with e | e
    · refine ⟨R.root.injective e,smul_left_injective ℝ (R.ne_zero k) ?_⟩
      rwa [e] at h
    have hh := restricted_strict hδ (hα i)
    rw [e,map_neg] at hh
    exact (not_lt.mpr (neg_nonpos.mpr (restricted_strict hδ hk).le) hh).elim
  have eq (d : ℝ) :
      d * (Fintype.card {i // c i • R.root (α i) = d • R.root k} : ℝ) =
      ∑ i, if α i = k ∧ c i = d then d else 0 := by
    rw [Fintype.card_subtype,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    simp only [he]
  simp_rw [eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : α i = k <;> simp [hi,hd i]

end Langlands.RealCoveringGroups.StandardIntegral
