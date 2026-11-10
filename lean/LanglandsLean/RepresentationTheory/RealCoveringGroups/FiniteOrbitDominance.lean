import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Dominant representatives in finite invariant sets

Home node: unitary_shimura.finite_orbit_dominance.
The given group acts on the original finite set. A linear functional
maximal on an orbit excludes every negative reflection evaluation.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- Maximizing a linear functional on a finite invariant orbit gives
a vector nonnegative on every represented reflection functional.

Blueprint: unitary_shimura.finite_orbit_dominance
-/
theorem exists_smul_nonnegative_of_finite_invariant_set
    {Γ X J : Type*} [Group Γ] [AddCommGroup X] [Module ℝ X] [MulAction Γ X]
    (D : Set X) (hfinite : D.Finite) (hstable : ∀ g : Γ, ∀ x ∈ D, g • x ∈ D)
    (α : J → Module.Dual ℝ X) (r : J → X) (q : Module.Dual ℝ X)
    (hpos : ∀ j, 0 < q (r j))
    (hreflect : ∀ j, ∃ s : Γ, ∀ x ∈ D, s • x = x - α j x • r j)
    (x : X) (hx : x ∈ D) : ∃ g : Γ, ∀ j, 0 ≤ α j (g • x) := by
  classical
  let S : Set X := Set.range fun g : Γ ↦ g • x
  have hS : S.Finite := hfinite.subset (by rintro _ ⟨g, rfl⟩; exact hstable g x hx)
  have hSne : S.Nonempty := ⟨x, ⟨1, one_smul Γ x⟩⟩
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image S q hS hSne
  obtain ⟨g, rfl⟩ := hy
  refine ⟨g, fun j ↦ ?_⟩
  by_contra hbad
  have hneg : α j (g • x) < 0 := lt_of_not_ge hbad
  obtain ⟨s, hs⟩ := hreflect j
  have hsS : s • (g • x) ∈ S := ⟨s * g, mul_smul s g x⟩
  have hle := hmax _ hsS
  rw [hs (g • x) (hstable g x hx), map_sub, q.map_smul (α j (g • x)) (r j)] at hle
  change q (g • x) - α j (g • x) * q (r j) ≤ q (g • x) at hle
  have hp : 0 < -(α j (g • x) * q (r j)) := neg_pos.mpr (mul_neg_of_neg_of_pos hneg (hpos j))
  linarith

end Langlands.RealCoveringGroups
