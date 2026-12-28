import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerIsotypicMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerMultiplicityDuality

/-! # Irreducibility of the compact multiplicity representation

Home entry: `unitary_shimura.compact_multiplicity_weyl_action`.
The criterion following ABPTV Definition 10.5 compares the quotient action
with the action of the compact normalizer on the inducing isotypic subspace.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Representation OrderDual
open scoped MonoidAlgebra

private def subrepresentationDualOrderIso {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    Subrepresentation ρ ≃o (Subrepresentation ρ.dual)ᵒᵈ where
  toFun S := toDual
    { toSubmodule := S.toSubmodule.dualAnnihilator
      apply_mem_toSubmodule := fun g f hf ↦ by
        apply (S.toSubmodule.mem_dualAnnihilator (ρ.dual g f)).mpr
        intro v hv
        exact (S.toSubmodule.mem_dualAnnihilator f).mp hf _
          (S.apply_mem_toSubmodule g⁻¹ hv) }
  invFun T :=
    { toSubmodule := (ofDual T).toSubmodule.dualCoannihilator
      apply_mem_toSubmodule := fun g v hv ↦ by
        apply (Submodule.mem_dualCoannihilator _).mpr
        intro f hf
        have hg := (ofDual T).apply_mem_toSubmodule g⁻¹ hf
        have hz := (Submodule.mem_dualCoannihilator v).mp hv (ρ.dual g⁻¹ f) hg
        simpa only [Representation.dual_apply, Module.Dual.transpose_apply,
          LinearMap.comp_apply, inv_inv] using hz }
  left_inv S := Subrepresentation.toSubmodule_injective Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv T := Subrepresentation.toSubmodule_injective Subspace.dualCoannihilator_dualAnnihilator_eq
  map_rel_iff' := Subspace.dualAnnihilator_le_dualAnnihilator_iff

/-- A finite-dimensional complex representation is irreducible if and only
if its contragredient is irreducible.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem irreducible_dual_iff {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    IsIrreducible ρ.dual ↔ IsIrreducible ρ :=
  isSimpleOrder_iff_isSimpleOrder_orderDual.trans
    (subrepresentationDualOrderIso ρ).isSimpleOrder_iff.symm

/-- An equivalence of complex representations preserves irreducibility. -/
theorem irreducible_equiv_iff {G V F : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
    {ρ : Representation ℂ G V} {τ : Representation ℂ G F} (e : ρ.Equiv τ) :
    IsIrreducible ρ ↔ IsIrreducible τ := by
  rw [irreducible_iff_isSimpleModule_asModule, irreducible_iff_isSimpleModule_asModule]
  let q := LinearEquiv.ofBijective
    (IntertwiningMap.equivLinearMapAsModule ρ τ e.toIntertwiningMap) e.bijective
  exact ⟨fun h ↦ IsSimpleModule.congr q.symm, fun h ↦ IsSimpleModule.congr q⟩

/-- The Weyl representation in Definition 10.5 is irreducible precisely
when the compact normalizer acts irreducibly on the inducing isotypic subspace.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem compactMultiplicityRepresentation_irreducible_iff
    {G V F : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ V] [FiniteDimensional ℂ F]
    (A K : Subgroup G) [Finite ↥(A ⊓ K)]
    (δ : Representation ℂ ↥(A ⊓ K) F) [IsIrreducible δ]
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K F)
    (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ) :
    let D := A.subgroupOf (K ⊓ Subgroup.normalizer A)
    let τ := compactNormalizerTypeRestriction A K μ
    let τ₀ := compactNormalizerTypeRestriction A K μ₀
    IsIrreducible (compactMultiplicityRepresentation (μ := μ) hδ) ↔
      IsIrreducible (normalizerIsotypicSubrepresentation D τ₀ τ).toRepresentation := by
  intro D τ τ₀
  let e := (normalizerCartanIntersectionEquiv A K).trans (MulEquiv.subgroupCongr (inf_comm K A))
  let : Finite D := Finite.of_equiv ↥(A ⊓ K) e.symm.toEquiv
  have hres : τ₀.comp D.subtype = δ.comp e.toMonoidHom := by
    rw [← hδ]
    rfl
  let : IsIrreducible (τ₀.comp D.subtype) := by
    rw [hres]
    exact (irreducible_comp_surjective_iff e.toMonoidHom e.surjective δ).mpr inferInstance
  let σ := normalizerMultiplicityRepresentation D τ₀ τ
  exact (irreducible_equiv_iff (compactMultiplicityRepresentationEquivNormalizer (μ := μ) hδ)).symm.trans
    ((irreducible_equiv_iff (normalizerMultiplicityDualEquiv D τ₀ τ)).trans
      ((irreducible_dual_iff σ).trans
        ((normalizerTensorRepresentation_irreducible_iff D τ₀ σ).symm.trans
          (irreducible_equiv_iff (normalizerIsotypicEvaluationEquiv D τ₀ τ)))))

end Langlands.RealCoveringGroups
