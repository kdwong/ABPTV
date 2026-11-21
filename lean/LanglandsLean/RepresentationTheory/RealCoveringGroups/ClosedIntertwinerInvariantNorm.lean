import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClosedRangeRepresentationIntertwiners
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# The unitary form through the original closed intertwiner

The existing target inner product is pulled back by the original
continuous equivariant map. The continuous inverse on its same original
closed range gives a positive lower bound in the original source norm;
the original forward operator norm gives the upper bound. No topology
on the original representation is replaced without these two bounds.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original injective closed-range equivariant map into a unitary
Hilbert representation gives an invariant Hermitian form equivalent to
the prescribed source norm, with explicit positive bounds.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_invariant_hermitianForm_with_norm_bounds_of_closed_intertwiner
    {G V U : Type*} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (π : ContRepresentation ℂ G V) (σ : ContRepresentation ℂ G U)
    (hσ : ∀ (g : G) (u z : U), inner ℂ (σ g u) (σ g z) = inner ℂ u z)
    (F : V →L[ℂ] U) (hF : ∀ (g : G) (v : V), F (π g v) = σ g (F v))
    (hinjective : Function.Injective F) (hclosed : IsClosed (Set.range F)) :
    ∃ (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (a B : ℝ),
      b.IsSymm ∧
      (∀ (g : G) (v w : V), b (π g v) (π g w) = b v w) ∧
      0 < a ∧ 0 < B ∧
      (∀ v : V, a * ‖v‖ ^ 2 ≤ (b v v).re) ∧
      ∀ v : V, (b v v).re ≤ B * ‖v‖ ^ 2 := by
  let e := F.equivRange hinjective hclosed
  let D := ‖e.symm.toContinuousLinearMap‖ + 1
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  let a := (D⁻¹) ^ 2
  let B := ‖F‖ ^ 2 + 1
  let b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun v w ↦ inner ℂ (F v) (F w))
      (fun v w z ↦ by simp only [map_add, inner_add_left])
      (fun z v w ↦ by simp only [map_smul, inner_smul_left])
      (fun v w z ↦ by simp only [map_add, inner_add_right])
      (fun z v w ↦ by simp only [map_smul, inner_smul_right])
  have hbpoint (v w : V) : b v w = inner ℂ (F v) (F w) := rfl
  have hbself (v : V) : (b v v).re = ‖F v‖ ^ 2 := by
    rw [hbpoint]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (F v)).symm
  have hsourceBound (v : V) : ‖v‖ ≤ D * ‖F v‖ := by
    have h := e.symm.toContinuousLinearMap.le_opNorm (e v)
    rw [e.symm_apply_apply] at h
    have hnorm : ‖e v‖ = ‖F v‖ := rfl
    rw [hnorm] at h
    apply h.trans
    dsimp only [D]
    nlinarith [norm_nonneg (F v)]
  have hlower (v : V) : a * ‖v‖ ^ 2 ≤ (b v v).re := by
    rw [hbself]
    have hdiv : ‖v‖ / D ≤ ‖F v‖ :=
      (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hsourceBound v)
    have hdivnonnegative : 0 ≤ ‖v‖ / D := div_nonneg (norm_nonneg _) hD.le
    calc
      a * ‖v‖ ^ 2 = (‖v‖ / D) ^ 2 := by dsimp only [a]; rw [div_eq_mul_inv]; ring
      _ ≤ ‖F v‖ ^ 2 := by nlinarith [norm_nonneg (F v)]
  have hupper (v : V) : (b v v).re ≤ B * ‖v‖ ^ 2 := by
    rw [hbself]
    have h := F.le_opNorm v
    have hnorm : ‖F v‖ ^ 2 ≤ ‖F‖ ^ 2 * ‖v‖ ^ 2 := by
      calc
        _ ≤ (‖F‖ * ‖v‖) ^ 2 := by
          nlinarith [norm_nonneg (F v), norm_nonneg F, norm_nonneg v]
        _ = _ := by ring
    apply hnorm.trans
    dsimp only [B]
    nlinarith [sq_nonneg ‖v‖]
  refine ⟨b, a, B, ?_, ?_, ?_, ?_, hlower, hupper⟩
  · constructor
    intro v w
    change star (inner ℂ (F v) (F w)) = inner ℂ (F w) (F v)
    exact inner_conj_symm (F w) (F v)
  · intro g v w
    rw [hbpoint, hbpoint, hF, hF, hσ]
  · dsimp only [a]
    exact sq_pos_of_pos (inv_pos.mpr hD)
  · dsimp only [B]
    positivity

set_option backward.isDefEq.respectTransparency false in
/-- The actual composed-intertwiner eigenvalue criterion gives the
invariant Hermitian form with bounds in the original source topology.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_invariant_hermitianForm_with_norm_bounds_of_composite_eigenvalue
    {G V U : Type*} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (π : ContRepresentation ℂ G V) (σ : ContRepresentation ℂ G U)
    (hσ : ∀ (g : G) (u z : U), inner ℂ (σ g u) (σ g z) = inner ℂ u z)
    (hirr : ∀ S : Submodule ℂ V, IsClosed (S : Set V) →
      (∀ (g : G) (v : V), v ∈ S → π g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (F : V →L[ℂ] U) (L : U →L[ℂ] V)
    (hF : ∀ (g : G) (v : V), F (π g v) = σ g (F v))
    (hL : ∀ (g : G) (u : U), L (σ g u) = π g (L u))
    (λ : ℂ) (hλ : λ ≠ 0)
    (hEigen : Module.End.HasEigenvalue (F.comp L).toLinearMap λ) :
    ∃ (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (a B : ℝ),
      b.IsSymm ∧
      (∀ (g : G) (v w : V), b (π g v) (π g w) = b v w) ∧
      0 < a ∧ 0 < B ∧
      (∀ v : V, a * ‖v‖ ^ 2 ≤ (b v v).re) ∧
      ∀ v : V, (b v v).re ≤ B * ‖v‖ ^ 2 := by
  obtain ⟨hinjective, hclosed, _⟩ :=
    closed_range_intertwiner_of_composite_nonzero_eigenvalue π σ hirr F L hF hL λ hλ hEigen
  exact exists_invariant_hermitianForm_with_norm_bounds_of_closed_intertwiner
    π σ hσ F hF hinjective hclosed

end Langlands.RealCoveringGroups
