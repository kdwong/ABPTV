import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteUnitaryCommutantBlocks
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteProductTrace
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic

/-!
# The actual commutant multiplication trace from its identity diagonals

The original bounded commutant is constructed and made finite dimensional
by its actual continuous-intertwiner block equivalence. Left multiplication
by an operator whose original diagonal blocks are identities has identity
diagonal endomorphisms on all these actual block spaces. The finite-product
trace formula therefore gives the dimension of the original commutant,
which is positive. Neither finiteness nor the nonzero trace is assumed.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- The actual original bounded commutant and identity diagonal blocks
give a nonzero left-multiplication trace equal to its actual dimension.
This follows from continuous Schur and the exact original block maps.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem unitary_commutant_mul_trace_eq_finrank_of_identity_diagonal
    {H I : Type*} [Group H] [Fintype I] [DecidableEq I] [Nonempty I]
    (W : I → Type*) [∀ i, NormedAddCommGroup (W i)]
    [∀ i, InnerProductSpace ℂ (W i)] [∀ i, CompleteSpace (W i)] [∀ i, Nontrivial (W i)]
    (κ : ∀ i, ContRepresentation ℂ H (W i))
    (hκ : ∀ i h v w, inner ℂ (κ i h v) (κ i h w) = inner ℂ v w)
    (hirr : ∀ i, ∀ S : Submodule ℂ (W i), IsClosed (S : Set (W i)) →
      (∀ h v, v ∈ S → κ i h v ∈ S) → S = ⊥ ∨ S = ⊤)
    (σ : ContRepresentation ℂ H (PiLp 2 W))
    (hσ : ∀ (h : H) (u : PiLp 2 W) (i : I), (σ h u) i = κ i h (u i)) :
    let B := Subalgebra.centralizer ℂ (Set.range σ)
    let c := PiLp.continuousLinearEquiv 2 ℂ W
    ∀ A : B,
      (∀ (i : I) (w : W i),
        ((A : PiLp 2 W →L[ℂ] PiLp 2 W) (c.symm (Pi.single i w))) i = w) →
      Module.Finite ℂ B ∧
      LinearMap.trace ℂ B (LinearMap.mul ℂ B A) = (Module.finrank ℂ B : ℂ) ∧
      LinearMap.trace ℂ B (LinearMap.mul ℂ B A) ≠ 0 := by
  classical
  dsimp only
  let U := PiLp 2 W
  let B := Subalgebra.centralizer ℂ (Set.range σ)
  let M := fun p : I × I ↦ ContIntertwiningMap (κ p.2) (κ p.1)
  let c := PiLp.continuousLinearEquiv 2 ℂ W
  obtain ⟨e, he, heInv, hfinite⟩ :=
    exists_finite_unitary_commutant_block_equiv W κ hκ hirr σ hσ
  letI : Module.Finite ℂ B := hfinite
  letI (p : I × I) : Module.Finite ℂ (M p) :=
    module_finite_continuous_unitary_intertwiners
      (κ p.2) (κ p.1) (hκ p.2) (hκ p.1) (hirr p.2) (hirr p.1)
  intro A hA
  let L : Module.End ℂ B := LinearMap.mul ℂ B A
  let T : Module.End ℂ (∀ p : I × I, M p) := e.conj L
  have hsingle (p : I × I) (Y : M p) (w : W p.2) :
      (e.symm (Pi.single p Y) : U →L[ℂ] U) (c.symm (Pi.single p.2 w)) =
        c.symm (Pi.single p.1 (Y w)) := by
    rw [heInv]
    rw [Finset.sum_eq_single p]
    · simp only [Pi.single_eq_same]
      rfl
    · intro r _ hr
      simp only [Pi.single_eq_of_ne hr, ContIntertwiningMap.zero_apply,
        Pi.single_zero, map_zero]
    · intro hp
      exact (hp (Finset.mem_univ p)).elim
  have hdiag (p : I × I) : (LinearMap.proj p).comp
      (T.comp (LinearMap.single ℂ M p)) = (LinearMap.id : Module.End ℂ (M p)) := by
    apply LinearMap.ext
    intro Y
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro w
    change e (A * e.symm (Pi.single p Y)) p w = Y w
    rw [he]
    change (A.val ((e.symm (Pi.single p Y) : U →L[ℂ] U)
      (c.symm (Pi.single p.2 w)))) p.1 = Y w
    rw [hsingle, hA]
  have htrace := trace_eq_finrank_of_identity_coordinate_diagonal M T hdiag
  change LinearMap.trace ℂ (∀ p : I × I, M p) (e.conj L) =
    (Module.finrank ℂ (∀ p : I × I, M p) : ℂ) at htrace
  rw [LinearMap.trace_conj', ← e.finrank_eq] at htrace
  have hdim : 0 < Module.finrank ℂ B := Module.finrank_pos
  refine ⟨hfinite, htrace, ?_⟩
  rw [htrace]
  exact Nat.cast_ne_zero.mpr (ne_of_gt hdim)

end Langlands.RealCoveringGroups
