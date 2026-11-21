import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.Basic

/-! Semisimplicity from a spanning finite group and detection by a faithful module. -/

noncomputable section

open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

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

end Langlands.RealCoveringGroups
