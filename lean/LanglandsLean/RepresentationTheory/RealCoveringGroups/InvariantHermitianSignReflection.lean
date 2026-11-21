import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianMultiplicityOne

/-! # Reflection of unitarizability from invariant Hermitian diagonal signs -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem hermitian_diag_eq_zero_of_re
    {V : Type*} [AddCommGroup V] [Module ℂ V] (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : b.IsSymm) (v : V) (hr : (b v v).re = 0) : b v v = 0 := by
  have hi := congrArg Complex.im (hb.eq v v)
  simp only [Complex.conj_im] at hi
  apply Complex.ext
  · exact hr
  · change (b v v).im = 0
    linarith only [hi]

private theorem isUnitarizable_of_irreducible_nonneg_invariantHermitianForm
    {C L V : Type*} [Group C] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (ρ : Representation ℂ C V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hirr : ∀ S : Submodule ℂ V, (∀ c v, v ∈ S → ρ c v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : IsInvariantHermitianForm ρ σ b)
    (hn : b ≠ 0) (hnn : ∀ v, 0 ≤ (b v v).re) :
    IsUnitarizable ρ σ := by
  have hker : b.ker = ⊥ := (hirr b.ker
    (fun c _ hv ↦ hermitian_radical_group_stable ρ b hb.2.1 c hv)
    (fun X _ hv ↦ hermitian_radical_lie_stable σ b hb.2.2 X hv)).resolve_right
      (fun h ↦ hn (LinearMap.ker_eq_top.mp h))
  refine (isUnitarizable_iff ρ σ).mpr ⟨b, hb, fun v hv ↦ ?_⟩
  apply lt_of_le_of_ne (hnn v)
  intro he
  have hm := (mem_hermitian_radical_iff_self_eq_zero b hb.1 hnn v).mpr
    (hermitian_diag_eq_zero_of_re b hb.1 v he.symm)
  exact hv (by simpa only [hker, Submodule.mem_bot] using hm)

set_option backward.isDefEq.respectTransparency false in
/-- Suppose both signs of the inducing form are detected by the
ambient form. If the ambient module is irreducible and unitarizable
and has a compact type of multiplicity one, an irreducible inducing
module with a nonzero invariant Hermitian form is unitarizable.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem isUnitarizable_of_invariantHermitianForm_of_detected_signs
    {C L V K G W U : Type*} [Group C] [LieRing L] [LieAlgebra ℝ L]
    [Group K] [LieRing G] [LieAlgebra ℝ G]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (ρ : Representation ℂ C V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (π : Representation ℂ K W) (A : G →ₗ⁅ℝ⁆ Module.End ℂ W)
    (hirrV : ∀ S : Submodule ℂ V, (∀ c v, v ∈ S → ρ c v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hirrW : ∀ S : Submodule ℂ W, (∀ k w, w ∈ S → π k w ∈ S) →
      (∀ X w, w ∈ S → A X w ∈ S) → S = ⊥ ∨ S = ⊤)
    (hlf : IsLocallyFinite π) (τ : Representation ℂ K U) (j : τ.IntertwiningMap π)
    (hj : j ≠ 0) (hm : Module.finrank ℂ (τ.IntertwiningMap π) = 1)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : IsInvariantHermitianForm ρ σ b) (hn : b ≠ 0)
    (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hH : IsInvariantHermitianForm π A H)
    (hneg : ∀ v, (b v v).re < 0 → ∃ w, (H w w).re < 0)
    (hpos : ∀ v, 0 < (b v v).re → ∃ w, 0 < (H w w).re)
    (hunit : IsUnitarizable π A) :
    IsUnitarizable ρ σ := by
  have hnonneg (h : ∀ w, 0 ≤ (H w w).re) (v : V) : 0 ≤ (b v v).re := by
    by_contra! hv
    obtain ⟨w, hw⟩ := hneg v hv
    exact (not_lt_of_ge (h w)) hw
  have hnonpos (h : ∀ w, (H w w).re ≤ 0) (v : V) : (b v v).re ≤ 0 := by
    by_contra! hv
    obtain ⟨w, hw⟩ := hpos v hv
    exact (not_lt_of_ge (h w)) hw
  have hne : H ≠ 0 := by
    intro hz
    have h₁ := hnonneg (by simp [hz])
    have h₂ := hnonpos (by simp [hz])
    have ht : b.ker = ⊤ := by
      apply top_unique
      intro v _
      apply (mem_hermitian_radical_iff_self_eq_zero b hb.1 h₁ v).mpr
      exact hermitian_diag_eq_zero_of_re b hb.1 v (le_antisymm (h₂ v) (h₁ v))
    exact hn (LinearMap.ker_eq_top.mp ht)
  obtain h | h := invariantHermitianForm_definite_of_unitarizable_of_multiplicity_one
    π A hlf hirrW τ j hj hm H hH hunit hne
  · refine isUnitarizable_of_irreducible_nonneg_invariantHermitianForm ρ σ hirrV b hb hn
      (hnonneg fun w ↦ ?_)
    by_cases hw : w = 0
    · simp [hw]
    · exact (h w hw).le
  · have hb' : IsInvariantHermitianForm ρ σ (-b) := by
      refine ⟨⟨fun v w ↦ ?_⟩, fun c v w ↦ ?_, fun X v w ↦ ?_⟩
      · simp only [LinearMap.neg_apply, map_neg, hb.1.eq]
      · simp only [LinearMap.neg_apply, hb.2.1]
      · simp only [LinearMap.neg_apply, ← neg_add, hb.2.2, neg_zero]
    refine isUnitarizable_of_irreducible_nonneg_invariantHermitianForm ρ σ hirrV (-b)
      hb' (neg_ne_zero.mpr hn) (fun v ↦ ?_)
    have h' := hnonpos (fun w ↦ by
      by_cases hw : w = 0
      · simp [hw]
      · exact (h w hw).le) v
    simpa only [LinearMap.neg_apply, Complex.neg_re] using neg_nonneg.mpr h'

end Langlands.RealCoveringGroups
