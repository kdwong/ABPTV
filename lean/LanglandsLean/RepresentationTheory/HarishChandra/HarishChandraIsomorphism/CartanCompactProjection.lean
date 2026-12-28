import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CartanKillingProjection

/-!
# Compatibility of Cartan and compact-complement projections

The Killing form pairs the two eigenspaces of a Cartan involution
trivially, so the Cartan projection factors through its negative eigenspace.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]

set_option backward.isDefEq.respectTransparency false in
omit [Module.Finite ℂ g] in
private theorem killingForm_lieEquiv_apply (θ : g ≃ₗ⁅ℂ⁆ g) (X Y : g) :
    killingForm ℂ g (θ X) (θ Y) = killingForm ℂ g X Y := by
  let e := θ.toLinearEquiv
  have he :
      LieAlgebra.ad ℂ g (θ X) ∘ₗ LieAlgebra.ad ℂ g (θ Y) =
        e.conj (LieAlgebra.ad ℂ g X ∘ₗ LieAlgebra.ad ℂ g Y) := by
    apply LinearMap.ext
    intro Z
    change ⁅θ X, ⁅θ Y, Z⁆⁆ = θ ⁅X, ⁅Y, θ.symm Z⁆⁆
    rw [θ.map_lie, θ.map_lie, θ.apply_symm_apply]
  rw [killingForm_apply_apply, killingForm_apply_apply, he, LinearMap.trace_conj']

set_option backward.isDefEq.respectTransparency false in
/-- A Killing-adjoint Cartan projection annihilates the fixed eigenspace
of an involution acting as minus one on the Cartan.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem cartanProjection_eq_on_compact_complement
    [IsKilling ℂ g] (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : ∀ Y : h, θ (Y : g) = -(Y : g))
    (p : Submodule ℂ g) (q : g →ₗ[ℂ] p)
    (hq : ∀ X : g, θ (X - (q X : g)) = X - (q X : g))
    (π : g →ₗ[ℂ] h)
    (hπ : ∀ (Y : h) (X : g), (killingForm ℂ g).restrict h.toSubmodule Y (π X) =
      killingForm ℂ g (Y : g) X) :
    π.comp (p.subtype.comp q) = π := by
  apply LinearMap.ext
  intro X
  have hz (Y : h) : killingForm ℂ g (Y : g) (X - (q X : g)) = 0 := by
    have he := killingForm_lieEquiv_apply θ (Y : g) (X - (q X : g))
    rw [hθ Y, hq X, map_neg, LinearMap.neg_apply] at he
    linear_combination -(1 / 2 : ℂ) * he
  let C := (killingForm ℂ g).restrict h.toSubmodule
  apply (C.flip.toDual (killingForm_restrict_cartan_nondegenerate h).flip).injective
  ext Y
  change C Y (π (q X : g)) = C Y (π X)
  rw [hπ, hπ]
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz Y) |>.symm

set_option backward.isDefEq.respectTransparency false in
/-- The Killing-adjoint Cartan projection intertwines a Lie automorphism
and its restriction to the Cartan.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem cartanProjection_intertwines_preserving_automorphism
    [IsKilling ℂ g] (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (f : g ≃ₗ⁅ℂ⁆ g) (u : h ≃ₗ[ℂ] h) (hu : ∀ Y : h, (u Y : g) = f (Y : g))
    (π : g →ₗ[ℂ] h)
    (hπ : ∀ (Y : h) (X : g), (killingForm ℂ g).restrict h.toSubmodule Y (π X) =
      killingForm ℂ g (Y : g) X) :
    ∀ X : g, π (f X) = u (π X) := by
  intro X
  let C := (killingForm ℂ g).restrict h.toSubmodule
  apply (C.flip.toDual (killingForm_restrict_cartan_nondegenerate h).flip).injective
  ext Y
  obtain ⟨Z, rfl⟩ := u.surjective Y
  change C (u Z) (π (f X)) = C (u Z) (u (π X))
  rw [hπ, hu Z, killingForm_lieEquiv_apply]
  change killingForm ℂ g (Z : g) X = killingForm ℂ g (u Z : g) (u (π X) : g)
  rw [hu Z, hu (π X), killingForm_lieEquiv_apply]
  exact (hπ Z X).symm

end Langlands.RealCoveringGroups
