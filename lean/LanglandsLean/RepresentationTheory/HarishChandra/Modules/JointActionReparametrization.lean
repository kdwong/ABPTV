import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionEquivalence

/-!
# Surjective comparison of generated action algebras

Surjective homomorphisms of the acting group and complex Lie algebra leave
their endomorphism images unchanged. An ambient intertwining equivalence
therefore identifies the original generated algebra with the canonical
target generated algebra, acting on the original target space.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K K' g h W : Type*} [Group K] [Group K']
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup W] [Module ℂ W]

/-- Surjective changes of both acting objects preserve the actual generated
subalgebra of endomorphisms of the original target representation space.

Blueprint: unitary_shimura.joint_action_algebra
-/
theorem jointActionAlgebra_comp_eq_of_surjective
    (π : Representation ℂ K' W) (τ : h →ₗ⁅ℂ⁆ Module.End ℂ W)
    (q : K →* K') (hq : Function.Surjective q)
    (t : g →ₗ⁅ℂ⁆ h) (ht : Function.Surjective t) :
    jointActionAlgebra (π.comp q) (τ.comp t) = jointActionAlgebra π τ := by
  have hK : Set.range (π.comp q) = Set.range π := by
    exact hq.range_comp π
  have hL : Set.range (τ.comp t) = Set.range τ := by
    exact ht.range_comp τ
  change Algebra.adjoin ℂ (Set.range (π.comp q) ∪ Set.range (τ.comp t)) = _
  rw [hK, hL]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An intertwining equivalence through surjective compact and complex Lie
maps identifies the original source algebra with the canonical target
algebra. The evaluation identity holds on the original representation spaces.

Blueprint: unitary_shimura.joint_action_algebra
-/
theorem exists_jointActionAlgebra_equiv_of_surjective_intertwining_equiv
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (π : Representation ℂ K' W) (τ : h →ₗ⁅ℂ⁆ Module.End ℂ W)
    (q : K →* K') (hq : Function.Surjective q)
    (t : g →ₗ⁅ℂ⁆ h) (ht : Function.Surjective t)
    (e : Representation.Equiv ρ (π.comp q))
    (hLie : ∀ X v, e (σ X v) = τ (t X) (e v)) :
    ∃ E : jointActionAlgebra ρ σ ≃ₐ[ℂ] jointActionAlgebra π τ,
      ∀ (a : jointActionAlgebra ρ σ) v, e (a.val v) = (E a).val (e v) := by
  obtain ⟨E, hE⟩ := exists_jointActionAlgebra_equiv_of_intertwining_equiv
    ρ σ (π.comp q) (τ.comp t) e hLie
  let E' := E.trans (Subalgebra.equivOfEq _ _
    (jointActionAlgebra_comp_eq_of_surjective π τ q hq t ht))
  exact ⟨E', hE⟩

end Langlands.RealCoveringGroups
