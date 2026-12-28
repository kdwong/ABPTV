import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionGenerators

/-! # Conjugation of the joint action algebra by an intertwining equivalence -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An equivalence intertwining the group and Lie algebra actions conjugates
their joint action algebras. The resulting algebra equivalence intertwines
evaluation on the original representation spaces.

Blueprint: unitary_shimura.joint_action_algebra
-/
theorem exists_jointActionAlgebra_equiv_of_intertwining_equiv
    {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (π : Representation ℂ K W) (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (e : Representation.Equiv ρ π) (hLie : ∀ X v, e (σ X v) = τ X (e v)) :
    ∃ E : jointActionAlgebra ρ σ ≃ₐ[ℂ] jointActionAlgebra π τ,
      ∀ (a : jointActionAlgebra ρ σ) v, e (a.val v) = (E a).val (e v) := by
  let c := e.toLinearEquiv.conjAlgEquiv ℂ
  have hK (k : K) : c (ρ k) = π k := by
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    change e (ρ k (e.symm (e v))) = π k (e v)
    rw [e.symm_apply_apply]
    exact e.toIntertwiningMap.isIntertwining ρ π k v
  have hL (X : g) : c (σ X) = τ X := by
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    change e (σ X (e.symm (e v))) = τ X (e v)
    rw [e.symm_apply_apply]
    exact hLie X v
  have hmap : (jointActionAlgebra ρ σ).map c.toAlgHom = jointActionAlgebra π τ := by
    change (Algebra.adjoin ℂ (Set.range ρ ∪ Set.range σ)).map c.toAlgHom =
      Algebra.adjoin ℂ (Set.range π ∪ Set.range τ)
    rw [AlgHom.map_adjoin, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    have heK : c.toAlgHom ∘ ρ = π := funext hK
    have heL : c.toAlgHom ∘ σ = τ := funext hL
    rw [heK, heL]
  let E := (c.subalgebraMap (jointActionAlgebra ρ σ)).trans
    (Subalgebra.equivOfEq _ _ hmap)
  refine ⟨E, fun a v ↦ ?_⟩
  change e (a.val v) = e (a.val (e.symm (e v)))
  rw [e.symm_apply_apply]

end Langlands.RealCoveringGroups
