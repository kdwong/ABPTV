import LanglandsLean.RepresentationTheory.HarishChandra.Modules.SphericalTypeSemilinearEquivalence

/-!
# The original spherical joint actions under a surjective comparison

The original generated action algebras are identified by conjugation through
the given ambient equivalence. Distinguished spherical existence and
uniqueness transfer algebraically, without a compact Lie structure above.
Every quotient comparison retains the original target action algebra.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K K' g h V W : Type*} [Group K] [Group K']
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (π : Representation ℂ K' W) (τ : h →ₗ⁅ℂ⁆ Module.End ℂ W)

local notation "κ" => jointActionCompactHom ρ σ
local notation "κ'" => jointActionCompactHom π τ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Surjective changes of the compact group and complex Lie algebra preserve
the distinguished spherical property of the two original joint actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDistinguishedJointTypeSubquotient_trivial_iff_of_surjective_intertwining_equiv
    (q : K →* K') (hq : Function.Surjective q)
    (t : g →ₗ⁅ℂ⁆ h) (ht : Function.Surjective t)
    (eV : Representation.Equiv ρ (π.comp q))
    (heV : ∀ X v, eV (σ X v) = τ (t X) (eV v)) :
    HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ) ρ σ ↔
      HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K' ℂ) π τ := by
  obtain ⟨E, hE⟩ := exists_jointActionAlgebra_equiv_of_surjective_intertwining_equiv
    ρ σ π τ q hq t ht eV heV
  let : RingHomInvPair E.toRingHom E.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv E.toRingEquiv
  let : RingHomInvPair E.symm.toRingHom E.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm E.toRingEquiv
  let eA : V ≃ₛₗ[E.toRingHom] W := {
    eV.toLinearEquiv.toEquiv with
    map_add' := eV.map_add
    map_smul' := fun a v ↦ hE a v }
  have hκ (k : K) : E (κ k) = κ' (q k) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := eV.surjective w
    exact (hE (κ k) v).symm.trans
      (eV.toIntertwiningMap.isIntertwining ρ (π.comp q) k v)
  have hmodules := hasDistinguishedTypeSubquotient_trivial_iff_of_semilinearEquiv
    E eA κ ((κ').comp q) hκ
  have hgroups := hasDistinguishedTypeSubquotient_trivial_comp_iff_of_surjective
    (V := W) κ' q hq
  exact hmodules.trans hgroups.symm

end Langlands.RealCoveringGroups
