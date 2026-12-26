import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Irreducible

/-! Exhaustion of irreducible group restrictions by a faithful algebra module. -/

noncomputable section

namespace Langlands.RealCoveringGroups

section
open scoped MonoidAlgebra

/-- An algebra spanned by a finite group is semisimple when the group
order is nonzero in the coefficient field. -/
theorem isSemisimpleRing_of_finite_group_span
    (k A G : Type*) [Field k] [Ring A] [Algebra k A] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] (a : G →* A)
    (ha : Submodule.span k (Set.range a) = ⊤) : IsSemisimpleRing A := by
  let F : k[G] →ₐ[k] A := MonoidAlgebra.lift k A G a
  have hr : F.toLinearMap.range = ⊤ := by
    apply top_unique
    rw [← ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact ⟨MonoidAlgebra.of k G g, by simp [F]⟩
  have hF : Function.Surjective F := LinearMap.range_eq_top.mp hr
  exact F.toRingHom.isSemisimpleRing_of_surjective hF

/-- Every simple module over a semisimple ring has a nonzero linear map
to every faithful module. -/
theorem exists_nonzero_linearMap_to_faithful_module
    (A M V : Type*) [Ring A] [IsSemisimpleRing A]
    [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [AddCommGroup V] [Module A V] [FaithfulSMul A V] :
    ∃ f : M →ₗ[A] V, f ≠ 0 := by
  classical
  letI : Nontrivial M := IsSimpleModule.nontrivial A M
  obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule A M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hj : (e m : A) ≠ 0 := by
    intro h
    apply hm
    apply e.injective
    rw [map_zero]
    exact Subtype.ext h
  obtain ⟨v, hv⟩ : ∃ v : V, (e m : A) • v ≠ 0 := by
    by_contra hn
    apply hj
    apply eq_of_smul_eq_smul (α := V)
    intro v
    have h : (e m : A) • v = 0 := by
      by_contra h
      exact hn ⟨v, h⟩
    simpa only [zero_smul] using h
  let f : M →ₗ[A] V :=
    { toFun := fun x ↦ (e x : A) • v
      map_add' := by
        intro x y
        rw [map_add]
        exact add_smul _ _ _
      map_smul' := by
        intro a x
        rw [map_smul]
        exact smul_assoc a (e x : A) v }
  refine ⟨f, ?_⟩
  intro h
  apply hv
  have he : f m = 0 := by rw [h]; rfl
  exact he

/-- A separating family of maps from a faithful module to simple modules
contains every simple isomorphism class over a semisimple ring. -/
theorem exists_linearEquiv_to_constituent_of_faithful_module
    (A M V : Type*) [Ring A] [IsSemisimpleRing A]
    [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [AddCommGroup V] [Module A V] [FaithfulSMul A V]
    {I : Type*} {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]
    [∀ i, IsSimpleModule A (W i)]
    (p : ∀ i, V →ₗ[A] W i)
    (hp : ∀ v, (∀ i, p i v = 0) → v = 0) :
    ∃ i, Nonempty (M ≃ₗ[A] W i) := by
  classical
  obtain ⟨f, hf⟩ := exists_nonzero_linearMap_to_faithful_module A M V
  by_contra hn
  have hz (i : I) : (p i).comp f = 0 := by
    by_contra h
    have hb := (LinearMap.bijective_or_eq_zero ((p i).comp f)).resolve_right h
    exact hn ⟨i, ⟨LinearEquiv.ofBijective ((p i).comp f) hb⟩⟩
  apply hf
  apply LinearMap.ext
  intro m
  apply hp
  intro i
  exact LinearMap.congr_fun (hz i) m
end

section
open Representation
open scoped MonoidAlgebra
variable {k A G M N : Type*} [Field k] [Ring A] [Algebra k A] [Group G]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- An irreducible group restriction makes the ambient algebra module simple. -/
theorem isSimpleModule_of_irreducible_group_action
    (a : G →* A) (ρ : Representation k G M) [IsIrreducible ρ]
    (hρ : ∀ g x, ρ g x = a g • x) : IsSimpleModule A M := by
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial k[G] _
  letI : Nontrivial M := (Representation.asModuleEquiv ρ).symm.toEquiv.nontrivial
  letI : Nontrivial (Submodule A M) := nontrivial_of_ne ⊥ ⊤ (by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    have hm : v ∈ (⊥ : Submodule A M) := by rw [h]; exact Submodule.mem_top
    exact hv hm)
  rw [isSimpleModule_iff]
  apply IsSimpleOrder.of_forall_eq_top
  intro U hU
  let E : Subrepresentation ρ :=
    { toSubmodule := U.restrictScalars k
      apply_mem_toSubmodule := fun g {x} hx ↦ by
        rw [hρ]
        exact U.smul_mem (a g) hx }
  have hE : E ≠ ⊥ := by
    intro h
    apply hU
    apply (Submodule.eq_bot_iff U).mpr
    intro x hx
    have hm : x ∈ E := hx
    rw [h] at hm
    exact hm
  have ht : E = ⊤ := (eq_bot_or_eq_top E).resolve_left hE
  apply top_unique
  intro x _
  have hm : x ∈ E := by rw [ht]; trivial
  exact hm

/-- An algebra-linear equivalence intertwines every compatible group action. -/
def representationEquiv_of_algebraLinearEquiv
    (a : G →* A) (ρ : Representation k G M) (σ : Representation k G N)
    (hρ : ∀ g x, ρ g x = a g • x) (hσ : ∀ g x, σ g x = a g • x)
    (e : M ≃ₗ[A] N) : ρ.Equiv σ := by
  refine Representation.Equiv.mk (e.restrictScalars k) ?_
  intro g
  apply LinearMap.ext
  intro x
  change e (ρ g x) = σ g (e x)
  rw [hρ, e.map_smul, hσ]
end
open Representation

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
