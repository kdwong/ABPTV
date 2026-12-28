import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.ComplexifiedSymbolEvaluation

/-!
# Restriction of invariant symbols

Evaluations on a subset meeting every compact orbit separate invariant
symbols. Consequently an adjoint-invariant lift of the restriction to
the split Cartan gives a lift of the full compact-invariant symbol.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- Restriction of separating covariant evaluations to a set meeting
every orbit separates invariant vectors.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem injOn_linearMap_of_orbit_evaluations
    {K X Y S T : Type*} [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (r : K → X → X) (R : K → S →ₗ[ℂ] S) (j : Y → X)
    (e : X → Module.Dual ℂ S) (d : Y → Module.Dual ℂ T) (q : S →ₗ[ℂ] T)
    (hsep : ∀ s, (∀ x, e x s = 0) → s = 0)
    (he : ∀ k x s, e (r k x) (R k s) = e x s)
    (hj : ∀ y s, d y (q s) = e (j y) s)
    (horbit : ∀ x, ∃ k y, r k x = j y) :
    Set.InjOn q {s | ∀ k, R k s = s} := by
  intro s hs t ht hst
  apply sub_eq_zero.mp
  apply hsep
  intro x
  obtain ⟨k, y, hky⟩ := horbit x
  have hfix : R k (s - t) = s - t := by rw [map_sub, hs k, ht k]
  rw [← he k x (s - t), hfix, hky, ← hj, map_sub, hst, sub_self, map_zero]

end Langlands.RealCoveringGroups
