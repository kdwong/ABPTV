import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteIndexUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaUnitarity

/-! # Unitarizability under restriction of the odd orthogonal compact group -/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
/-- The finite-index comparison for an irreducible compatible pair of
actions, retaining the given homomorphism into the compact group. -/
theorem JointRepresentation.isUnitarizable_iff_comp_of_finiteIndex
    {K K' L : Type*} [Group K] [Group K'] [LieRing L] [LieAlgebra ℝ L]
    (X : JointRepresentation.{0} K (ℂ ⊗[ℝ] L))
    (f : K' →* K) [f.range.FiniteIndex]
    (hirr : IsSimpleModule (jointActionAlgebra X.compactAction X.lieAction) X.V)
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k Z v, X.compactAction k (X.lieAction Z v) =
      X.lieAction (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) Z)
        (X.compactAction k v)) :
    X.IsUnitarizable ↔
      RealCoveringGroups.IsUnitarizable (X.compactAction.comp f) (realLieAction X.lieAction) := by
  let : IsSimpleModule (jointActionAlgebra X.compactAction X.lieAction) X.V := hirr
  let : Nontrivial X.V := IsSimpleModule.nontrivial
    (jointActionAlgebra X.compactAction X.lieAction) X.V
  have hR (P : Submodule ℂ X.V) (hK : ∀ k v, v ∈ P → X.compactAction k v ∈ P)
      (hL : ∀ Y v, v ∈ P → realLieAction X.lieAction Y v ∈ P) : P = ⊥ ∨ P = ⊤ := by
    have hL' (Z : ℂ ⊗[ℝ] L) (v : X.V) (hv : v ∈ P) : X.lieAction Z v ∈ P := by
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | tmul z Y =>
        rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, LinearMap.smul_apply]
        exact P.smul_mem z (hL Y v hv)
      | add Z W hZ hW =>
        rw [map_add, LinearMap.add_apply]
        exact P.add_mem hZ hW
    obtain ⟨Q, rfl⟩ := (exists_jointActionSubmodule_iff X.compactAction X.lieAction P).2 ⟨hK, hL'⟩
    rcases eq_bot_or_eq_top Q with h | h <;> simp [h]
  have hf : RealCoveringGroups.IsUnitarizable X.compactAction (realLieAction X.lieAction) ↔
      RealCoveringGroups.IsUnitarizable (X.compactAction.comp f.range.subtype)
        (realLieAction X.lieAction) :=
    isUnitarizable_iff_comp_finiteIndex f.range X.compactAction (realLieAction X.lieAction)
      (fun k Y ↦ adj k Y)
      (fun k Y v ↦ by
        simpa only [realLieAction_apply, TensorProduct.map_tmul, LinearMap.id_apply] using
          hcov k (1 ⊗ₜ[ℝ] Y) v)
      hR
  exact hf.trans (isUnitarizable_comp_iff_of_surjective f.rangeRestrict
    f.rangeRestrict_surjective (X.compactAction.comp f.range.subtype)
      (realLieAction X.lieAction)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The unitarizability of a class is equivalent to the unitarizability of
the restriction of any representative, for an irreducible compatible pair
of actions and a compact subgroup of finite index. -/
theorem JointRepresentation.isUnitarizableClass_iff_comp_of_finiteIndex
    {K K' L : Type*} [Group K] [Group K'] [LieRing L] [LieAlgebra ℝ L]
    (X Y : JointRepresentation.{0} K (ℂ ⊗[ℝ] L))
    (f : K' →* K) [f.range.FiniteIndex]
    (hirr : IsSimpleModule (jointActionAlgebra Y.compactAction Y.lieAction) Y.V)
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k Z v, Y.compactAction k (Y.lieAction Z v) =
      Y.lieAction (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) Z)
        (Y.compactAction k v))
    (hClass : (Quotient.mk _ ⟨X, True.intro⟩ :
        JointRepresentation.IsomorphismClasses
          (fun _ : JointRepresentation.{0} K (ℂ ⊗[ℝ] L) ↦ True)) =
      Quotient.mk _ ⟨Y, True.intro⟩) :
    JointRepresentation.IsUnitarizableClass (Quotient.mk _ ⟨Y, True.intro⟩) ↔
      RealCoveringGroups.IsUnitarizable (X.compactAction.comp f) (realLieAction X.lieAction) := by
  have hIso : X.IsIsomorphic Y := Quotient.exact hClass
  obtain ⟨e, heK, heL⟩ := hIso
  let eK : Representation.Equiv (X.compactAction.comp f) (Y.compactAction.comp f) :=
    Representation.Equiv.mk e (fun t ↦ LinearMap.ext (heK (f t)))
  exact (Y.isUnitarizable_iff_comp_of_finiteIndex f hirr adj hcov).trans
    (isUnitarizable_iff_of_intertwining_equiv eK (fun Z v ↦ heL (1 ⊗ₜ[ℝ] Z) v)).symm

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.JointRepresentation.isUnitarizable_iff_comp_of_finiteIndex
#print axioms Langlands.RealCoveringGroups.JointRepresentation.isUnitarizableClass_iff_comp_of_finiteIndex
