import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSpanningAlgebraClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordHalfSpinAction

/-! Uniqueness of an irreducible restriction when the spanning algebra is a matrix algebra. -/

noncomputable section

open Module Representation

namespace Langlands.RealCoveringGroups

/-- If a finite subgroup spans an algebra identified with all endomorphisms
of a nonzero complex vector space, every algebra action irreducible on
that subgroup gives the same full group representation. -/
theorem nonempty_equiv_of_finite_spanning_fullEnd_action
    {A G H M V : Type*} [Ring A] [Algebra ℂ A] [Group G] [Group H] [Finite H]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (j : H →* G) (a : G →* A)
    (ha : Submodule.span ℂ (Set.range (a.comp j)) = ⊤)
    (F : A →ₐ[ℂ] Module.End ℂ M) (E : A ≃ₐ[ℂ] Module.End ℂ V)
    [IsIrreducible ((F.toMonoidHom.comp a).comp j)] :
    Nonempty (Representation.Equiv (F.toMonoidHom.comp a)
      (E.toAlgHom.toMonoidHom.comp a)) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  letI : NeZero (Nat.card H : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  letI : Module A M := Module.compHom M F.toRingHom
  letI : IsScalarTower ℂ A M := ⟨fun c x v ↦ by
    change F (c • x) v = c • F x v
    rw [map_smul, LinearMap.smul_apply]⟩
  letI : Module A V := Module.compHom V E.toRingHom
  letI : IsScalarTower ℂ A V := ⟨fun c x v ↦ by
    change E (c • x) v = c • E x v
    rw [map_smul, LinearMap.smul_apply]⟩
  letI : FaithfulSMul A V := ⟨fun {x y} h ↦ E.injective (LinearMap.ext h)⟩
  let ρ : Representation ℂ G M := F.toMonoidHom.comp a
  let σ : Representation ℂ G V := E.toAlgHom.toMonoidHom.comp a
  letI : IsIrreducible (σ.comp j) :=
    irreducible_of_spanning_algebraAction (a.comp j) E.toAlgHom ha E.surjective
  obtain ⟨u, hu⟩ := exists_representationEquiv_of_finite_spanning_algebra
    (V := V) (W := fun _ : Unit ↦ V) j a ha ρ (fun _ ↦ σ)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ LinearMap.id)
    (fun v hv ↦ hv ())
  exact hu

end Langlands.RealCoveringGroups
