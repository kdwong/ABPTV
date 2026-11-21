import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedSymbolEvaluation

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

/-- If restriction is injective on compact invariants, then a compatible
adjoint-invariant lift of the restricted symbol lifts the entire symbol.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_invariant_lift_of_injOn_restriction
    {K W U S T : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (D : U → Prop) (R : K → S →ₗ[ℂ] S) (A : W → T →ₗ[ℂ] T)
    (p : U →ₗ[ℂ] S) (q : S →ₗ[ℂ] T)
    (hinj : Set.InjOn q {s | ∀ k, R k s = s})
    (hR : ∀ b, D b → ∀ k, R k (p b) = p b)
    (hA : ∀ s, (∀ k, R k s = s) → ∀ w, A w (q s) = q s)
    (hC : ∀ t, (∀ w, A w t = t) → ∃ b, D b ∧ q (p b) = t)
    (s : S) (hs : ∀ k, R k s = s) :
    ∃ b, D b ∧ p b = s := by
  obtain ⟨b, hb, he⟩ := hC (q s) (hA s hs)
  exact ⟨b, hb, hinj (hR b hb) hs he⟩

end Langlands.RealCoveringGroups
