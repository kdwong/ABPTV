import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactInvariantFunctional
import Mathlib.RepresentationTheory.Intertwining

/-!
# Naturality of the original normalized compact functional

The original equivariant map pulls back the target functional. The unique
normalized source functional identifies that pullback, retaining the
explicit original nonzero normalization factor.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the actual original invariant functional equals the
original source functional divided by its prescribed nonzero value.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normalized_compactInvariant_functional_comp_equivariant
    {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [ChartedSpace H K] [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K V) (π : Representation ℂ K W)
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (hdim : Module.finrank ℂ ρ.invariants = 1)
    (v : ρ.invariants) (hv : v ≠ 0) (F : ρ.IntertwiningMap π)
    (lV : V →ₗ[ℂ] ℂ) (lW : W →ₗ[ℂ] ℂ) (c : ℂ) (hc : c ≠ 0)
    (hlV : lV (v : V) = c) (hlW : lW (F (v : V)) = 1)
    (hKV : ∀ (k : K) (x : V), lV (ρ k x) = lV x)
    (hKW : ∀ (k : K) (x : W), lW (π k x) = lW x) :
    lW.comp F.toLinearMap = c⁻¹ • lV := by
  obtain ⟨l, hl, huniq⟩ := existsUnique_normalized_compactInvariant_functional ρ hρ hdim v hv
  let a := lW.comp F.toLinearMap
  let b := c⁻¹ • lV
  have ha : a (v : V) = 1 ∧ ∀ (k : K) (x : V), a (ρ k x) = a x := by
    refine ⟨hlW, ?_⟩
    intro k x
    change lW (F (ρ k x)) = lW (F x)
    rw [F.isIntertwining ρ π k x, hKW]
  have hb : b (v : V) = 1 ∧ ∀ (k : K) (x : V), b (ρ k x) = b x := by
    constructor
    · change c⁻¹ • lV (v : V) = 1
      rw [hlV, smul_eq_mul, inv_mul_cancel₀ hc]
    · intro k x
      change c⁻¹ • lV (ρ k x) = c⁻¹ • lV x
      rw [hKV]
  exact (huniq a ha).trans (huniq b hb).symm

end Langlands.RealCoveringGroups
