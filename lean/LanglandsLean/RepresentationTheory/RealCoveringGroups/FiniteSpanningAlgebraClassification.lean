import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleFaithfulAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IrreducibleAlgebraAction

/-! Exhaustion of irreducible group restrictions by a faithful algebra module. -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

/-- Suppose a finite subgroup spans an algebra, and a faithful module has
a separating family of simple constituent projections. Every compatible
representation irreducible on that subgroup is equivalent to a constituent
as a representation of the full group. -/
theorem exists_representationEquiv_of_finite_spanning_algebra
    {k A G H M V I : Type*} [Field k] [Ring A] [Algebra k A]
    [Group G] [Group H] [Finite H] [NeZero (Nat.card H : k)]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup V] [Module A V] [FaithfulSMul A V]
    {W : I → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module k (W i)] [∀ i, Module A (W i)] [∀ i, IsScalarTower k A (W i)]
    (j : H →* G) (a : G →* A)
    (ha : Submodule.span k (Set.range (a.comp j)) = ⊤)
    (ρ : Representation k G M) (σ : ∀ i, Representation k G (W i))
    [IsIrreducible (ρ.comp j)] [∀ i, IsIrreducible ((σ i).comp j)]
    (hρ : ∀ g x, ρ g x = a g • x)
    (hσ : ∀ i g x, σ i g x = a g • x)
    (p : ∀ i, V →ₗ[A] W i)
    (hp : ∀ v, (∀ i, p i v = 0) → v = 0) :
    ∃ i, Nonempty (ρ.Equiv (σ i)) := by
  letI : IsSemisimpleRing A :=
    isSemisimpleRing_of_finite_group_span k A H (a.comp j) ha
  letI : IsSimpleModule A M := isSimpleModule_of_irreducible_group_action
    (a.comp j) (ρ.comp j) (fun h x ↦ hρ (j h) x)
  letI (i : I) : IsSimpleModule A (W i) := isSimpleModule_of_irreducible_group_action
    (a.comp j) ((σ i).comp j) (fun h x ↦ hσ i (j h) x)
  obtain ⟨i, ⟨e⟩⟩ := exists_linearEquiv_to_constituent_of_faithful_module A M V p hp
  exact ⟨i, ⟨representationEquiv_of_algebraLinearEquiv a ρ (σ i) hρ (hσ i) e⟩⟩

end Langlands.RealCoveringGroups
