import LanglandsLean.RepresentationTheory.HarishChandra.Induction.DistinguishedInducedConstituent
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantFormEquivalence

/-!
# Unitarizability of the distinguished constituent

The compact and Lie actions on each subquotient are restrictions of its
module action over the original joint action algebra. Real scalars on a
complex module are restricted along `ℝ → ℂ`.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

section Unitarity

variable {L U : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup U] [Module ℂ U]
  (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V) (μ : Representation ℂ K U)

attribute [local instance] complexModuleReal complexModuleScalarTower

/-- A joint action module is unitarizable when its induced compact action
and real Lie action preserve a positive definite Hermitian form.

Blueprint: harish_chandra.joint_unitarity, unitary_shimura.distinguished_constituent_actions
-/
def IsUnitarizableJointAction (W : Type*) [AddCommGroup W] [Module ℂ W]
    [Module (jointActionAlgebra ρ d) W] [IsScalarTower ℂ (jointActionAlgebra ρ d) W] : Prop :=
  IsUnitarizable (algebraActionRepresentation (jointActionCompactHom ρ d) W)
    (realLieAction (jointActionModuleLieHom ρ d W))

/-- Unitarizability is invariant under isomorphism of the modules carrying
the two original actions.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
theorem isUnitarizableJointAction_iff_of_equiv {W W' : Type*}
    [AddCommGroup W] [Module ℂ W] [Module (jointActionAlgebra ρ d) W]
    [IsScalarTower ℂ (jointActionAlgebra ρ d) W]
    [AddCommGroup W'] [Module ℂ W'] [Module (jointActionAlgebra ρ d) W']
    [IsScalarTower ℂ (jointActionAlgebra ρ d) W'] (e : W ≃ₗ[jointActionAlgebra ρ d] W') :
    IsUnitarizableJointAction ρ d W ↔ IsUnitarizableJointAction ρ d W' := by
  unfold IsUnitarizableJointAction
  refine isUnitarizable_iff_of_intertwining_equiv (.mk (e.restrictScalars ℂ) ?_) ?_
  · intro k
    ext v
    exact e.map_smul (jointActionCompactHom ρ d k) v
  · intro X v
    exact e.map_smul (jointActionLieHom ρ d (1 ⊗ₜ[ℝ] X)) v

attribute [local instance] jointActionSubmoduleAddCommGroup

set_option backward.isDefEq.respectTransparency false in
/-- The distinguished constituent is unitarizable if a simple subquotient
containing the specified compact type is unitarizable.

Blueprint: harish_chandra.joint_unitarity, unitary_shimura.distinguished_constituent_actions
-/
def IsUnitarizableDistinguishedConstituent : Prop :=
  ∃ (S : Submodule (jointActionAlgebra ρ d) V) (T : Submodule (jointActionAlgebra ρ d) S),
    IsSimpleModule (jointActionAlgebra ρ d) (S ⧸ T) ∧
    (∃ f : μ.IntertwiningMap (algebraActionRepresentation (jointActionCompactHom ρ d) (S ⧸ T)),
      f ≠ 0) ∧ IsUnitarizableJointAction ρ d (S ⧸ T)

set_option backward.isDefEq.respectTransparency false in
/-- Under the distinguished subquotient theorem the unitarizability
condition is independent of the simple subquotient chosen to represent it.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
theorem isUnitarizableDistinguishedConstituent_iff
    (h : HasDistinguishedJointTypeSubquotient μ ρ d)
    (S : Submodule (jointActionAlgebra ρ d) V) (T : Submodule (jointActionAlgebra ρ d) S)
    (hs : IsSimpleModule (jointActionAlgebra ρ d) (S ⧸ T))
    (f : μ.IntertwiningMap (algebraActionRepresentation (jointActionCompactHom ρ d) (S ⧸ T)))
    (hf : f ≠ 0) :
    IsUnitarizableDistinguishedConstituent ρ d μ ↔ IsUnitarizableJointAction ρ d (S ⧸ T) := by
  rcases h with ⟨P, N, _, _, huniq⟩
  refine ⟨?_, fun hU ↦ ⟨S, T, hs, ⟨f, hf⟩, hU⟩⟩
  rintro ⟨S', T', hs', ⟨f', hf'⟩, hU⟩
  obtain ⟨e⟩ := huniq S T hs f hf
  obtain ⟨e'⟩ := huniq S' T' hs' f' hf'
  exact (isUnitarizableJointAction_iff_of_equiv ρ d (e'.symm.trans e)).mp hU

end Unitarity

end Langlands.RealCoveringGroups
