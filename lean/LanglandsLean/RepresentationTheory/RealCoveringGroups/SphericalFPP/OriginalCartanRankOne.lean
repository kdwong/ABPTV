import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CartanMultiplicityRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootAdjoint

/-! # The original spherical Cartan factor from the admitted rank-one formulas

The quadratic, cubic, and skew-adjoint identities are proved from the
original root triple. Only the Section 13 scalar formulas and the
restriction of the compact-picture operator are assumed.
This belongs to task 11 of the fixed proof inventory.
-/

noncomputable section

open LieAlgebra LieModule Representation

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- On the actual Cartan part of the original compact multiplicity,
the admitted three rank-one scalars yield the normalized root factor.
No quadratic or cubic identity is left as a hypothesis.

Blueprint: unitary_shimura.spherical_fpp
-/
theorem original_cartan_rank_one_of_section13
    {G L : Type*} [Group G] [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (A K : Subgroup G) (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra]
    (β : a.root) (ρ : Representation ℂ K L)
    (j : a →ₗ[ℂ] CompactMultiplicity A K
      (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ)
    (hj : ∀ H X, j H X = killingForm ℂ L (H : L) X)
    (E F : L) (ht : IsSl2Triple ((IsKilling.coroot β.1 : a) : L) E F)
    (he : E ∈ rootSpace a (β.1 : a → ℂ))
    (hf : F ∈ rootSpace a (-(β.1 : a → ℂ)))
    (Q : Module.End ℂ (Module.Dual ℂ L))
    (T : Module.End ℂ (CompactMultiplicity A K
      (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ))
    (hrestriction : ∀ f, (T f).toLinearMap = Q f.toLinearMap)
    (z : ℂ) (hz : 1 + z ≠ 0) :
    let D := LieAlgebra.ad ℂ L ((2⁻¹ : ℂ) • (E - F))
    (∀ f, -D.dualMap f = 0 → Q f = f) →
    (∀ f, -D.dualMap f = Complex.I • f → Q f = ((1 - z) / (1 + z)) • f) →
    (∀ f, -D.dualMap f = -Complex.I • f → Q f = ((1 - z) / (1 + z)) • f) →
    ∀ H : a, T (j H) = j (normalizedWeylFactor
      ((IsKilling.rootSystem a).coreflection β).toLinearMap z H) := by
  intro D hzero hplus hminus H
  let U : L := (2⁻¹ : ℂ) • (E - F)
  let S : Module.End ℂ a := ((IsKilling.rootSystem a).coreflection β).toLinearMap
  have hskew (x y : L) : killingForm ℂ L (D x) y = -killingForm ℂ L x (D y) := by
    have h := traceForm_apply_lie_apply ℂ L L x U y
    rw [show ⁅x,U⁆ = -⁅U,x⁆ from (lie_skew x U).symm, map_neg, LinearMap.neg_apply] at h
    exact neg_eq_iff_eq_neg.mp h
  have hcubic (H : a) : D (D (D (H : L))) = -D (H : L) :=
    (compact_root_adjoint_on_cartan a β E F ht he hf H).2
  have hquadratic (H : a) : D (D (H : L)) =
      (1 / 2 : ℂ) • ((S H : L) - (H : L)) := by
    have hc := (compact_root_adjoint_on_cartan a β E F ht he hf H).1
    have hS : (S H : L) - (H : L) =
        -(β.1 H) • ((IsKilling.coroot β.1 : a) : L) := by
      dsimp [S]
      rw [RootPairing.coreflection_apply]
      change ((H : L) - β.1 H • ((IsKilling.coroot β.1 : a) : L)) - (H : L) = _
      module
    change ⁅U, ⁅U, (H : L)⁆⁆ = _
    rw [hc, hS]
    module
  exact rank_one_operator_on_cartan_compact_multiplicity A K a ρ j hj D S hskew
    hcubic hquadratic Q T hrestriction z hz hzero hplus hminus H

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.original_cartan_rank_one_of_section13
