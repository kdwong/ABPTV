import LanglandsLean.AlgebraicGroups.RootData.OddTypeBRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootSubspaceCompactAdjoint
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A strongly orthogonal spanning family in odd type B

Home node: `unitary_shimura.odd_type_b_strongly_orthogonal_family`.
The coordinate index is a disjoint union of pairs and one singleton.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module LieAlgebra LieModule
open scoped Classical

namespace Langlands.RealCoveringGroups

private theorem stronglyOrthogonal_symm
    {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (i j : ι) (h : P.IsStronglyOrthogonal i j) :
    P.IsStronglyOrthogonal j i := by
  obtain ⟨hne, hn, hadd, hsub⟩ := h
  refine ⟨hne.symm, ?_, ?_, ?_⟩
  · intro he
    exact hn (by rw [he, neg_neg])
  · simpa only [add_comm] using hadd
  · rintro ⟨k, hk⟩
    apply hsub
    refine ⟨P.reflectionPerm k k, ?_⟩
    rw [P.root_reflectionPerm, P.reflection_apply_self, hk]
    module


/-- Standard odd-rank B coordinates construct a strongly orthogonal family
with zero common root kernel, a selected strictly short member, and a
representative of each squared root length.

Blueprint: unitary_shimura.odd_type_b_strongly_orthogonal_family
-/
theorem exists_stronglyOrthogonal_family_with_short_of_rootSetB_odd
    {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [Fintype J] [Nonempty J]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (e : Basis ((J × Fin 2) ⊕ Unit) ℝ (Module.Dual ℝ a)) (c : ℝ) (hc : 0 < c)
    (hform : ∀ i j, ((IsKilling.rootSystem a).posRootForm ℤ).form (e i) (e j) =
      if i = j then c else 0)
    (hroots : Set.range (IsKilling.rootSystem a).root = Langlands.RootData.rootSetB e) :
    ∃ (S : Finset a.root) (s : a.root), s ∈ S ∧
      (IsKilling.rootSystem a).root s = e (Sum.inr ()) ∧
      (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal ∧
      (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥ ∧
      (∃ j ∈ S, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength s <
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j) ∧
      ∀ i : a.root, ∃ j ∈ S,
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j := by
  classical
  let P := IsKilling.rootSystem a
  let B := P.posRootForm ℤ
  obtain ⟨S, s, hs, hsroot, horth, hmax, hshort, hselect, hspan⟩ :=
    Langlands.RootData.exists_spanning_orthogonal_family_with_short_of_rootSetB_odd
      P B e c hc hform hroots
  have hS : (↑S : Set a.root).Pairwise P.IsStronglyOrthogonal := by
    intro i hi j hj hij
    by_cases his : i = s
    · have hjs : j ≠ s := fun h ↦ hij (his.trans h.symm)
      apply stronglyOrthogonal_symm P j i
      apply isStronglyOrthogonal_of_rootLength_max_in_addSubgroup a B ⊤ j i
        (fun k _ ↦ hmax j hj hjs k) (by trivial) (by trivial)
      exact horth hi hj hij
    · apply isStronglyOrthogonal_of_rootLength_max_in_addSubgroup a B ⊤ i j
        (fun k _ ↦ hmax i hi his k) (by trivial) (by trivial)
      exact horth hj hi hij.symm
  have hker : (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥ := by
    apply bot_unique
    intro x hx
    change x = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℝ x).mp
    intro f
    have hf : f ∈ Submodule.span ℝ (P.root '' (↑S : Set a.root)) :=
      hspan.symm ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j, hj, rfl⟩ := hf
      exact (iInf_le (fun j : S ↦ LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) ⟨j, hj⟩) hx
    | zero => simp
    | add f g hf hg ihf ihg => simpa only [LinearMap.add_apply, ihf, ihg, add_zero]
    | smul r f hf ih => simpa only [LinearMap.smul_apply, ih, smul_zero]
  exact ⟨S, s, hs, hsroot, hS, hker, hshort, hselect⟩

end Langlands.RealCoveringGroups
