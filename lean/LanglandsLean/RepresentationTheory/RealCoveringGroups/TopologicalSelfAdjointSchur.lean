import LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveOperatorKernel
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic

/-!
# The selfadjoint Schur argument on the original Hilbert space

The actual positive and negative parts commute with the original action
and have product zero. Original topological irreducibility makes a
nonzero commuting operator injective. Thus a selfadjoint commuting
operator is positive or negative. Subtraction of its original Rayleigh
scalar gives a zero quadratic value at a nonzero original vector, hence
a kernel vector and therefore the zero operator.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- Every selfadjoint bounded operator commuting with the actual
topologically irreducible Hilbert-space action is a real scalar identity.
The proof retains actual closed kernels and the original Hilbert topology.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem selfAdjoint_commuting_operator_eq_real_scalar
    {G E : Type*} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    (ρ : ContRepresentation ℂ G E)
    (hirr : ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
      (∀ (g : G) (v : E), v ∈ S → ρ g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hcomm : ∀ (g : G) (v : E), A (ρ g v) = ρ g (A v)) :
    ∃ r : ℝ, A = (r : ℂ) • ContinuousLinearMap.id ℂ E := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let r : ℝ := (inner ℂ (A v) v).re / ‖v‖ ^ 2
  let B : E →L[ℂ] E := A - (r : ℂ) • ContinuousLinearMap.id ℂ E
  have hrself : IsSelfAdjoint ((r : ℂ) • ContinuousLinearMap.id ℂ E) := by
    change star ((r : ℂ) • (1 : E →L[ℂ] E)) = (r : ℂ) • 1
    simp only [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hB : IsSelfAdjoint B := hA.sub hrself
  have hBcomm (g : G) (w : E) : B (ρ g w) = ρ g (B w) := by
    simp only [B, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, hcomm, map_sub, map_smul]
  have hBComm (g : G) : Commute B (ρ g) := by
    apply ContinuousLinearMap.ext
    exact hBcomm g
  have hBquad : (inner ℂ (B v) v).re = 0 := by
    have hvnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
    have hvre : (inner ℂ v v).re = ‖v‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    change (inner ℂ (A v - (r : ℂ) • v) v).re = 0
    rw [inner_sub_left, inner_smul_left]
    simp only [Complex.conj_ofReal, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hvre]
    dsimp only [r]
    field_simp [hvnorm]
    ring
  have hposcomm (g : G) (w : E) : B⁺ (ρ g w) = ρ g (B⁺ w) := by
    have h : Commute B⁺ (ρ g) := by
      simpa only [CFC.posPart_def] using (hBComm g).cfcₙ_real (fun x : ℝ ↦ x⁺)
    exact congrArg (fun D : E →L[ℂ] E ↦ D w) h.eq
  have hsign : 0 ≤ B ∨ B ≤ 0 := by
    by_cases hp : B⁺ = 0
    · exact Or.inr ((CFC.posPart_eq_zero_iff B hB).mp hp)
    · have hinj := injective_commuting_operator_of_topological_irreducible
        ρ hirr B⁺ hp hposcomm
      have hn : B⁻ = 0 := by
        ext w
        apply hinj
        change (B⁺ * B⁻) w = B⁺ 0
        rw [CFC.posPart_mul_negPart, map_zero]
        rfl
      exact Or.inl ((CFC.negPart_eq_zero_iff B hB).mp hn)
  have hBv : B v = 0 := by
    rcases hsign with hp | hn
    · exact positive_operator_apply_eq_zero_of_re_inner_eq_zero B hp v hBquad
    · have hnegquad : (inner ℂ ((-B) v) v).re = 0 := by
        simp only [ContinuousLinearMap.neg_apply, inner_neg_left, Complex.neg_re,
          hBquad, neg_zero]
      have h := positive_operator_apply_eq_zero_of_re_inner_eq_zero
        (-B) (neg_nonneg.mpr hn) v hnegquad
      simpa only [ContinuousLinearMap.neg_apply, neg_eq_zero] using h
  have hzero : B = 0 := by
    by_contra hne
    have hinj := injective_commuting_operator_of_topological_irreducible
      ρ hirr B hne hBcomm
    exact hv (hinj (hBv.trans B.map_zero.symm))
  exact ⟨r, sub_eq_zero.mp hzero⟩

end Langlands.RealCoveringGroups
