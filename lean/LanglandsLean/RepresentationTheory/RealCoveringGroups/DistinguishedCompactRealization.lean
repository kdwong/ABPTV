import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedInducedConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations

/-! # Distinguished subquotients from compact multiplicity one -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- A compact realization with multiplicity one gives the distinguished
simple subquotient for each transported joint action.

Blueprint: unitary_shimura.distinguished_induced_constituent
-/
theorem hasDistinguishedJointTypeSubquotient_of_compact_equiv
    {E H K g U V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    {μ : Representation ℂ K U} {ρ : Representation ℂ K V} {π : Representation ℂ K W}
    (s : g →ₗ⁅ℂ⁆ Module.End ℂ W) (e : Representation.Equiv ρ π)
    (hμ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) μ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1) :
    HasDistinguishedJointTypeSubquotient μ π s := by
  let F : μ.IntertwiningMap ρ ≃ₗ[ℂ] μ.IntertwiningMap π :=
    { toFun := fun f ↦ e.toIntertwiningMap.comp f
      invFun := fun f ↦ e.symm.toIntertwiningMap.comp f
      left_inv := fun f ↦ DFunLike.ext _ _ fun v ↦ e.symm_apply_apply (f v)
      right_inv := fun f ↦ DFunLike.ext _ _ fun v ↦ e.apply_symm_apply (f v)
      map_add' := fun f h ↦ DFunLike.ext _ _ fun v ↦ e.map_add (f v) (h v)
      map_smul' := fun c f ↦ DFunLike.ext _ _ fun v ↦ e.toLinearEquiv.map_smul c (f v) }
  have hπ := hρ.of_surjective e.toIntertwiningMap e.surjective
  have hdim : Module.finrank ℂ (μ.IntertwiningMap π) = 1 := F.finrank_eq.symm.trans hm
  apply hasDistinguishedTypeSubquotient_of_finrank_eq_one (jointActionCompactHom π s) hμ
  · simpa only [algebraActionRepresentation_jointActionCompactHom] using hπ
  · exact (congrArg (fun τ : Representation ℂ K W ↦ Module.finrank ℂ (μ.IntertwiningMap τ))
      (algebraActionRepresentation_jointActionCompactHom π s)).trans hdim

end Langlands.RealCoveringGroups
