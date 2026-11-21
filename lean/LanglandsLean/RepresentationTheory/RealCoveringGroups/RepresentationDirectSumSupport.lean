import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Algebra.DirectSum.Module

/-! Finite direct sums whose nonzero summands have specified indices. -/

noncomputable section

open scoped DirectSum

namespace Langlands.RealCoveringGroups

variable {k G J : Type*} [Field k] [Monoid G] [DecidableEq J] {V : J → Type*}
  [(j : J) → AddCommGroup (V j)] [(j : J) → Module k (V j)]
  (ρ : (j : J) → Representation k G (V j))

set_option backward.isDefEq.respectTransparency false in
/-- If all other summands are zero, the projection to the specified
summand is an equivalence of representations. -/
def representationDirectSumSingleEquiv (i : J)
    (h : ∀ j, j ≠ i → Subsingleton (V j)) :
    Representation.Equiv (Representation.directSum ρ) (ρ i) := by
  let P := DirectSum.component k J V i
  have hP (x : ⨁ j, V j) : P x = x i := rfl
  let L : (⨁ j, V j) ≃ₗ[k] V i := LinearEquiv.ofBijective P ⟨by
    intro x y hxy
    apply DFinsupp.ext
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [hP] using hxy
    · exact (h j hj).elim _ _, by
    intro x
    exact ⟨DirectSum.lof k J V i x, DirectSum.component.lof_self k i x⟩⟩
  refine Representation.Equiv.mk L ?_
  intro g
  apply LinearMap.ext
  intro x
  change P (DirectSum.lmap (fun j ↦ ρ j g) x) = ρ i g (P x)
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- If all other summands are zero, the two specified projections give
the product of the two remaining representations. -/
def representationDirectSumPairEquiv (i j : J) (hij : i ≠ j)
    (h : ∀ l, l ≠ i → l ≠ j → Subsingleton (V l)) :
    Representation.Equiv (Representation.directSum ρ) ((ρ i).prod (ρ j)) := by
  let P := (DirectSum.component k J V i).prod (DirectSum.component k J V j)
  have hP (x : ⨁ l, V l) : P x = (x i, x j) := rfl
  let L : (⨁ l, V l) ≃ₗ[k] V i × V j := LinearEquiv.ofBijective P ⟨by
    intro x y hxy
    rw [hP, hP] at hxy
    apply DFinsupp.ext
    intro l
    by_cases hi : l = i
    · subst l
      exact congrArg Prod.fst hxy
    by_cases hj : l = j
    · subst l
      exact congrArg Prod.snd hxy
    exact (h l hi hj).elim _ _, by
    rintro ⟨a, b⟩
    refine ⟨DirectSum.lof k J V i a + DirectSum.lof k J V j b, ?_⟩
    rw [hP]
    apply Prod.ext
    · change (DFinsupp.single i a + DFinsupp.single j b) i = a
      simp [DFinsupp.single_eq_of_ne hij]
    · change (DFinsupp.single i a + DFinsupp.single j b) j = b
      simp [DFinsupp.single_eq_of_ne (Ne.symm hij)]⟩
  refine Representation.Equiv.mk L ?_
  intro g
  apply LinearMap.ext
  intro x
  change P (DirectSum.lmap (fun j ↦ ρ j g) x) = (ρ i g (P x).1, ρ j g (P x).2)
  rfl

end Langlands.RealCoveringGroups
