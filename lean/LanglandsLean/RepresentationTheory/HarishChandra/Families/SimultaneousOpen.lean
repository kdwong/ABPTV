import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.LineValue
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OperatorValue

/-! # A common principal open set of isomorphisms -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {Ω : Type*} {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω}
  {σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ End ℂ (V i)}
  {r : I → I → Prop} {x : Ω}

set_option maxHeartbeats 1350000 in
/-- The representatives are simultaneously invertible outside the
zero set of a single function nonzero at specialization.

Blueprint: harish_chandra.simultaneous_open
-/
theorem IsRegularSpecialization.simultaneous_open [Finite I]
    (hi : ∀ i, ∀ z ∈ S, (joint (ρ i) (σ i z)).IsIrreducible)
    (T : ∀ i j, Hom (ρ i) (σ i x) (ρ j) (σ j x))
    (h : ∀ i j, r i j → T i j ≠ 0 ∧ IsRegularSpecialization R S x (σ i) (σ j) (T i j)) :
    ∃ d ∈ R, d x ≠ 0 ∧ ∃ A : ∀ i j, Ω → (ρ i).IntertwiningMap (ρ j),
      let U := S ∩ {z | d z ≠ 0}
      ∀ i j, r i j →
        HasOperatorValue R U x (A i j) (Hom.group (T i j)) ∧
        (∀ z ∈ U, ∀ X v, A i j z (σ i z X v) = σ j z X (A i j z v)) ∧
        ∀ z ∈ U, Function.Bijective (A i j z) := by
  classical
  let := Fintype.ofFinite I
  have aux (i j) : ∃ d ∈ R, d x ≠ 0 ∧ ∃ A : Ω → (ρ i).IntertwiningMap (ρ j),
      r i j →
        HasOperatorValue R S x A (Hom.group (T i j)) ∧
        (∀ z ∈ S, ∀ X v, A z (σ i z X v) = σ j z X (A z v)) ∧
        ∀ z ∈ S, d z ≠ 0 → A z ≠ 0 := by
    by_cases hr : r i j
    · obtain ⟨hn,A,hA,hT⟩ := h i j hr
      obtain ⟨v,f,hf⟩ : ∃ v, ∃ f : Dual ℂ (V j), f (T i j v) ≠ 0 := by
        by_contra! hh
        exact hn (DFunLike.ext _ _ fun w ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (hh w))
      obtain ⟨_,_,q,hq,hp,he,hv⟩ := hT v f
      refine ⟨q,hq,by rw [← hv]; exact mul_ne_zero hp hf,A,fun _ ↦ ⟨hT,hA,?_⟩⟩
      intro z hz he' h₀
      apply he'
      rw [← he z hz]
      change _ * f (A z v) = 0
      rw [h₀]
      exact mul_eq_zero_of_right _ (map_zero f)
    · exact ⟨1,R.one_mem,one_ne_zero,0,fun h ↦ (hr h).elim⟩
  choose D hD h₀ A hu using aux
  refine ⟨∏ i, ∏ j, D i j,R.prod_mem fun i _ ↦ R.prod_mem fun j _ ↦ hD i j,?_,A,?_⟩
  · simp only [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ h₀ i j
  intro U i j hr
  obtain ⟨hT,ha,hn⟩ := hu i j hr
  refine ⟨hT.restrict (fun _ hz ↦ hz.1),fun _ hz ↦ ha _ hz.1,fun z hz ↦ ?_⟩
  have hd : (∏ i, ∏ j, D i j) z ≠ 0 := hz.2
  simp only [Finset.prod_apply] at hd
  have hn' := hn z hz.1 (Finset.prod_ne_zero_iff.mp
    (Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _)) j (Finset.mem_univ _))
  have := hi i z hz.1
  have := hi j z hz.1
  let F : Hom (ρ i) (σ i z) (ρ j) (σ j z) :=
    mkHom (A i j z).toLinearMap ((A i j z).isIntertwining _ _) (ha z hz.1)
  have hne : F ≠ 0 := fun h ↦ hn' (DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun h v)
  exact ⟨(IsIrreducible.injective_or_eq_zero F).resolve_right hne,
    (IsIrreducible.surjective_or_eq_zero F).resolve_right hne⟩

end Langlands.HarishChandra
