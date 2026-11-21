import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic

/-!
# Original closed kernels and positive operators

Topological irreducibility is the literal condition on closed invariant
complex linear subspaces of the original normed representation. The
kernel of a bounded commuting operator is one such original subspace.
For a positive Hilbert operator, the existing continuous-functional-
calculus square root turns a zero quadratic value into a zero vector.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero bounded operator commuting with the original topologically
irreducible representation has zero actual closed kernel.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem injective_commuting_operator_of_topological_irreducible
    {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : ContRepresentation ℂ G E)
    (hirr : ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
      (∀ (g : G) (v : E), v ∈ S → ρ g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (D : E →L[ℂ] E) (hD : D ≠ 0)
    (hcomm : ∀ (g : G) (v : E), D (ρ g v) = ρ g (D v)) :
    Function.Injective D := by
  have hstable (g : G) (v : E) (hv : v ∈ D.ker) : ρ g v ∈ D.ker := by
    change D (ρ g v) = 0
    rw [hcomm, show D v = 0 from hv, map_zero]
  have hker : D.ker = ⊥ := by
    apply (hirr D.ker D.isClosed_ker hstable).resolve_right
    intro htop
    apply hD
    ext v
    have hv : v ∈ D.ker := htop ▸ Submodule.mem_top
    exact hv
  exact LinearMap.ker_eq_bot.mp hker

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- A zero original quadratic value of a positive bounded Hilbert
operator gives a vector in its actual original kernel.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem positive_operator_apply_eq_zero_of_re_inner_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : 0 ≤ A) (v : E)
    (hv : (inner ℂ (A v) v).re = 0) : A v = 0 := by
  let S := CFC.sqrt A
  have hS : IsSelfAdjoint S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hSq : S * S = A := CFC.sqrt_mul_sqrt_self A hA
  have hinner : inner ℂ (S v) (S v) = inner ℂ (A v) v := by
    have h := hS.isSymmetric (S v) v
    change inner ℂ ((S * S) v) v = inner ℂ (S v) (S v) at h
    rw [hSq] at h
    exact h.symm
  have hnorm : ‖S v‖ ^ 2 = 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner, hv]
  have hSv : S v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  calc
    A v = S (S v) := by rw [← hSq]; rfl
    _ = 0 := by rw [hSv, map_zero]

end Langlands.RealCoveringGroups
