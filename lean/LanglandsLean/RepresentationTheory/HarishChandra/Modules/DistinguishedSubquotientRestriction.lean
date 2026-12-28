import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.FiniteIndexUnitarity
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.UnitarySubquotients

/-!
# Restriction of a simple subquotient containing a fixed vector

The actions on the subquotient are the restrictions of its module action
over the original joint action algebra. A one-dimensional fixed space in
the ambient representation passes to a subquotient containing a fixed
vector. Normal finite-index restriction is then irreducible.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V S Q : Type*} [Group K] [TopologicalSpace K]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable [AddCommGroup S] [Module ℂ S] [Module ℝ S] [IsScalarTower ℝ ℂ S]
  [Module (jointActionAlgebra ρ σ) S] [IsScalarTower ℂ (jointActionAlgebra ρ σ) S]
  [AddCommGroup Q] [Module ℂ Q]
  [Module (jointActionAlgebra ρ σ) Q] [IsScalarTower ℂ (jointActionAlgebra ρ σ) Q]
  [IsSimpleModule (jointActionAlgebra ρ σ) Q]
  (H : Subgroup K) [H.Normal] [H.FiniteIndex]
  {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace C] {I : ModelWithCorners ℝ E C} [ChartedSpace C H]
  [IsTopologicalGroup H] [T2Space H] [CompactSpace H]

set_option backward.isDefEq.respectTransparency false in
/-- A simple subquotient containing a nonzero fixed vector restricts
irreducibly to a normal subgroup of finite index when the ambient restricted
compact action is smooth locally finite and its fixed space has dimension one.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isSimpleModule_restriction_of_simpleSubquotient
    (adj : K → g → g)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (hρ : IsSmoothLocallyFinite (I := I) (ρ.comp H.subtype))
    (j : S →ₗ[jointActionAlgebra ρ σ] V) (hj : Function.Injective j)
    (q : S →ₗ[jointActionAlgebra ρ σ] Q) (hq : Function.Surjective q)
    (hdim : Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) = 1)
    (w : Representation.invariants
      ((algebraActionRepresentation (jointActionCompactHom ρ σ) Q).comp H.subtype))
    (hw : w ≠ 0) :
    Module.finrank ℂ
      (Representation.invariants
        ((algebraActionRepresentation (jointActionCompactHom ρ σ) Q).comp H.subtype)) = 1 ∧
      IsSimpleModule
        (jointActionAlgebra
          ((algebraActionRepresentation (jointActionCompactHom ρ σ) Q).comp H.subtype)
          (jointActionModuleLieHom ρ σ Q)) Q := by
  let κ := jointActionCompactHom ρ σ
  let ρS : Representation ℂ H S := (algebraActionRepresentation κ S).comp H.subtype
  let ρQ : Representation ℂ K Q := algebraActionRepresentation κ Q
  let σQ := jointActionModuleLieHom ρ σ Q
  let jH : ρS.IntertwiningMap (ρ.comp H.subtype) :=
    ⟨j.restrictScalars ℂ, fun k ↦ by ext v; exact j.map_smul (κ k) v⟩
  let qH : ρS.IntertwiningMap (ρQ.comp H.subtype) :=
    ⟨q.restrictScalars ℂ, fun k ↦ by ext v; exact q.map_smul (κ k) v⟩
  have hfixed : Module.finrank ℂ (Representation.invariants (ρQ.comp H.subtype)) = 1 :=
    finrank_invariants_eq_one_of_subquotient hρ jH hj qH hq hdim w hw
  let : Nontrivial Q := IsSimpleModule.nontrivial (jointActionAlgebra ρ σ) Q
  refine ⟨hfixed, ?_⟩
  apply isSimpleModule_jointAction_of_normal_finiteIndex_of_finrank_invariants_eq_one
    ρQ σQ H adj (jointActionModuleLieHom_covariant ρ σ adj hcov)
  · exact (isSimpleModule_jointActionModule_iff ρ σ).mp inferInstance
  · exact hfixed

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V Q U : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]
  (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "A" => jointActionAlgebra ρ d
local notation "κ" => jointActionCompactHom ρ d

attribute [local instance] jointActionSubmoduleAddCommGroup

local instance (W : Type*) [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W
local instance (W : Type*) [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W

set_option backward.isDefEq.respectTransparency false in
/-- Unitarizability of a simple module carrying the original actions is
equivalent to unitarizability of its finite-index restriction.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizableJointAction_iff_comp_finiteIndex
    [Module A Q] [IsScalarTower ℂ A Q] [IsSimpleModule A Q]
    (H : Subgroup K) [H.FiniteIndex] (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v)) :
    IsUnitarizableJointAction ρ d Q ↔
      IsUnitarizable ((algebraActionRepresentation κ Q).comp H.subtype)
        (realLieAction (jointActionModuleLieHom ρ d Q)) := by
  let ρQ := algebraActionRepresentation κ Q
  let dQ := jointActionModuleLieHom ρ d Q
  let : Nontrivial Q := IsSimpleModule.nontrivial A Q
  have hcovQ := jointActionModuleLieHom_covariant ρ d
    (fun k ↦ TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k)) hcov (W := Q)
  have hcovR (k : K) (X : L) (v : Q) :
      ρQ k (realLieAction dQ X v) = realLieAction dQ (adj k X) (ρQ k v) := by
    simpa only [realLieAction_apply, TensorProduct.map_tmul, LinearMap.id_apply] using
      hcovQ k (1 ⊗ₜ[ℝ] X) v
  have hirr (P : Submodule ℂ Q)
      (hK : ∀ k v, v ∈ P → ρQ k v ∈ P)
      (hL : ∀ X v, v ∈ P → realLieAction dQ X v ∈ P) : P = ⊥ ∨ P = ⊤ := by
    apply (isSimpleModule_jointActionModule_iff ρ d).mp inferInstance P hK
    intro X v hv
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul z X =>
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, LinearMap.smul_apply]
      exact P.smul_mem z (hL X v hv)
    | add X Y hX hY =>
      rw [map_add, LinearMap.add_apply]
      exact P.add_mem hX hY
  exact isUnitarizable_iff_comp_finiteIndex H ρQ (realLieAction dQ)
    (fun k X ↦ adj k X) hcovR hirr

end Langlands.RealCoveringGroups
