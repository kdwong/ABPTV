import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedInducedConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HermitianHarishChandraModules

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

/-- The original Lie action with codomain restricted to the algebra generated
by the compact and Lie actions.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
def jointActionLieHom : g →ₗ⁅ℂ⁆ jointActionAlgebra ρ σ where
  toLinearMap := σ.toLinearMap.codRestrict (jointActionAlgebra ρ σ).toSubmodule
    (fun X ↦ Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩))
  map_lie' := fun {X Y} ↦ Subtype.ext (σ.map_lie X Y)

/-- On a module over the joint action algebra, the Lie action is obtained
by restricting its module action along the original Lie homomorphism.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
def jointActionLieRepresentation (W : Type*) [AddCommGroup W] [Module ℂ W]
    [Module (jointActionAlgebra ρ σ) W] [IsScalarTower ℂ (jointActionAlgebra ρ σ) W] :
    g →ₗ⁅ℂ⁆ Module.End ℂ W :=
  (Algebra.lsmul ℂ ℂ W : jointActionAlgebra ρ σ →ₐ[ℂ] Module.End ℂ W).toLieHom.comp
    (jointActionLieHom ρ σ)

section Unitarity

variable {L U : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup U] [Module ℂ U]
  (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V) (μ : Representation ℂ K U)

local instance distinguishedConstituentRealModule (W : Type*) [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W
local instance distinguishedConstituentScalarTower (W : Type*) [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W

/-- A joint action module is unitarizable when its induced compact action
and real Lie action preserve a positive definite Hermitian form.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
def IsUnitarizableJointAction (W : Type*) [AddCommGroup W] [Module ℂ W]
    [Module (jointActionAlgebra ρ d) W] [IsScalarTower ℂ (jointActionAlgebra ρ d) W] : Prop :=
  IsUnitarizable (algebraActionRepresentation (jointActionCompactHom ρ d) W)
    (realLieAction (jointActionLieRepresentation ρ d W))

private theorem isUnitarizableJointAction_of_equiv {W W' : Type*}
    [AddCommGroup W] [Module ℂ W] [Module (jointActionAlgebra ρ d) W]
    [IsScalarTower ℂ (jointActionAlgebra ρ d) W]
    [AddCommGroup W'] [Module ℂ W'] [Module (jointActionAlgebra ρ d) W']
    [IsScalarTower ℂ (jointActionAlgebra ρ d) W'] (e : W ≃ₗ[jointActionAlgebra ρ d] W')
    (h : IsUnitarizableJointAction ρ d W') : IsUnitarizableJointAction ρ d W := by
  obtain ⟨b, ⟨hs, hK, hL⟩, hp⟩ := (isUnitarizable_iff _ _).mp h
  let f : W ≃ₗ[ℂ] W' := e.restrictScalars ℂ
  let form : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w ↦ b (f v) (f w))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp)
  have hk (k : K) (v : W) :
      f (algebraActionRepresentation (jointActionCompactHom ρ d) W k v) =
        algebraActionRepresentation (jointActionCompactHom ρ d) W' k (f v) :=
    e.map_smul (jointActionCompactHom ρ d k) v
  have hl (X : L) (v : W) :
      f (realLieAction (jointActionLieRepresentation ρ d W) X v) =
        realLieAction (jointActionLieRepresentation ρ d W') X (f v) :=
    e.map_smul (jointActionLieHom ρ d (1 ⊗ₜ[ℝ] X)) v
  apply (isUnitarizable_iff _ _).mpr
  refine ⟨form, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun v w ↦ hs.eq (f v) (f w)⟩
  · intro k v w
    change b (f _) (f _) = b (f v) (f w)
    rw [hk, hk]
    exact hK k _ _
  · intro X v w
    change b (f _) (f w) + b (f v) (f _) = 0
    rw [hl, hl]
    exact hL X _ _
  · intro v hv
    exact hp (f v) (fun he ↦ hv (f.injective (he.trans f.map_zero.symm)))

/-- Unitarizability is invariant under isomorphism of the modules carrying
the two original actions.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
theorem isUnitarizableJointAction_iff_of_equiv {W W' : Type*}
    [AddCommGroup W] [Module ℂ W] [Module (jointActionAlgebra ρ d) W]
    [IsScalarTower ℂ (jointActionAlgebra ρ d) W]
    [AddCommGroup W'] [Module ℂ W'] [Module (jointActionAlgebra ρ d) W']
    [IsScalarTower ℂ (jointActionAlgebra ρ d) W'] (e : W ≃ₗ[jointActionAlgebra ρ d] W') :
    IsUnitarizableJointAction ρ d W ↔ IsUnitarizableJointAction ρ d W' :=
  ⟨isUnitarizableJointAction_of_equiv ρ d e.symm, isUnitarizableJointAction_of_equiv ρ d e⟩

local instance (S : Submodule (jointActionAlgebra ρ d) V) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ d) (M := V) S

set_option backward.isDefEq.respectTransparency false in
/-- The distinguished constituent is unitarizable if a simple subquotient
containing the specified compact type is unitarizable.

Blueprint: unitary_shimura.distinguished_constituent_actions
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

section ParameterFamily

variable {A L U : Type*} [AddCommGroup A] [Module ℝ A] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup U] [Module ℂ U] {W : (A →ₗ[ℝ] ℂ) → Type*}
  [∀ ν, AddCommGroup (W ν)] [∀ ν, Module ℂ (W ν)]

/-- The complementary series obtained directly from a family of principal
series actions and its prescribed compact type. For each parameter the
unitarizability test is on the simple subquotient containing that type.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
def distinguishedComplementarySeries (μ : Representation ℂ K U)
    (r : ∀ ν, Representation ℂ K (W ν))
    (d : ∀ ν, (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ (W ν)) : Set (A →ₗ[ℝ] ℂ) :=
  {ν | IsUnitarizableDistinguishedConstituent (r ν) (d ν) μ}

variable {A' K' L' U' : Type*} [AddCommGroup A'] [Module ℝ A'] [Group K']
  [LieRing L'] [LieAlgebra ℝ L'] [AddCommGroup U'] [Module ℂ U']
  {W' : (A' →ₗ[ℝ] ℂ) → Type*} [∀ η, AddCommGroup (W' η)] [∀ η, Module ℂ (W' η)]

/-- The set formulation of the unitary Shimura correspondence on the
distinguished subquotients of the two specified principal series families.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
def DistinguishedUnitaryShimuraCorrespondence (D : A' ≃ₗ[ℝ] A)
    (μ : Representation ℂ K U) (r : ∀ ν, Representation ℂ K (W ν))
    (d : ∀ ν, (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ (W ν))
    (μ' : Representation ℂ K' U') (r' : ∀ η, Representation ℂ K' (W' η))
    (d' : ∀ η, (ℂ ⊗[ℝ] L') →ₗ⁅ℂ⁆ Module.End ℂ (W' η)) : Prop :=
  Set.BijOn (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap)
    (distinguishedComplementarySeries μ r d) (distinguishedComplementarySeries μ' r' d')

end ParameterFamily

end Langlands.RealCoveringGroups
