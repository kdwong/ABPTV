import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OrdinaryParameters
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.LineValue

/-! # One domain of isomorphisms for all prescribed specializations -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {σ : ∀ i, ℂ → g →ₗ⁅ℂ⁆ End ℂ (V i)}
  {r : I → I → Prop} {x : ℂ}

local notation "R" => Algebra.adjoin ℂ (Set.range (fun a : Dual ℂ ℂ ↦ (a : ℂ → ℂ)))

set_option maxHeartbeats 1350000 in
/-- On a common co-countable set the families specialize as prescribed
and are isomorphisms between simple modules.

Blueprint: harish_chandra.simultaneous_parameters
-/
theorem IsLineSpecialization.simultaneous [Finite I]
    (hs : ∀ i, {z | ¬(joint (ρ i) (σ i z)).IsIrreducible}.Countable)
    (T : ∀ i j, Hom (ρ i) (σ i x) (ρ j) (σ j x))
    (h : ∀ i j, r i j → T i j ≠ 0 ∧ IsLineSpecialization x (σ i) (σ j) (T i j)) :
    ∃ (S : Set ℂ) (A : ∀ i j, ℂ → (ρ i).IntertwiningMap (ρ j)),
      Sᶜ.Countable ∧ x ∉ S ∧
      (∀ i, ∀ z ∈ S, (joint (ρ i) (σ i z)).IsIrreducible) ∧
      ∀ i j, r i j →
        HasOperatorValue R S x (A i j) (Hom.group (T i j)) ∧
        (∀ z ∈ S, ∀ X v, A i j z (σ i z X v) = σ j z X (A i j z v)) ∧
        ∀ z ∈ S, Function.Bijective (A i j z) := by
  classical
  have aux (i j) : ∃ (D : Set ℂ) (A : ℂ → (ρ i).IntertwiningMap (ρ j)),
      D.Countable ∧ (r i j →
        HasOperatorValue R Dᶜ x A (Hom.group (T i j)) ∧
        (∀ z ∉ D, ∀ X v, A z (σ i z X v) = σ j z X (A z v)) ∧
        ∀ z ∉ D, A z ≠ 0) := by
    by_cases hr : r i j
    · obtain ⟨hn,D,hd,A,hA,hT⟩ := h i j hr
      obtain ⟨v,f,hf⟩ : ∃ v, ∃ f : Dual ℂ (V j), f (T i j v) ≠ 0 := by
        by_contra! hh
        exact hn (DFunLike.ext _ _ fun w ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (hh w))
      have hfin := (hT v f).finite_vanishing hf
      have hv : HasOperatorValue R Dᶜ x A (Hom.group (T i j)) := hT
      refine ⟨_,A,hd.union hfin.countable,fun _ ↦
        ⟨hv.restrict (fun _ hz he ↦ hz (.inl he)),fun _ hz ↦ hA _ (fun he ↦ hz (.inl he)),?_⟩⟩
      intro z hz he
      exact hz (.inr ⟨fun h ↦ hz (.inl h),by rw [he]; exact map_zero f⟩)
    · exact ⟨∅,0,Set.countable_empty,fun h ↦ (hr h).elim⟩
  choose D A hd hu using aux
  let S := (insert x ((⋃ i, {z | ¬(joint (ρ i) (σ i z)).IsIrreducible}) ∪
    ⋃ i, ⋃ j, D i j))ᶜ
  have hS : Sᶜ.Countable := by
    rw [show Sᶜ = _ from compl_compl _]
    exact ((Set.countable_iUnion hs).union
      (Set.countable_iUnion fun i ↦ Set.countable_iUnion (hd i))).insert _
  have hi (i) (z) (hz : z ∈ S) : (joint (ρ i) (σ i z)).IsIrreducible :=
    Classical.byContradiction fun h ↦ hz (.inr (.inl (Set.mem_iUnion.mpr ⟨i,h⟩)))
  refine ⟨S,A,hS,fun h ↦ h (Set.mem_insert _ _),hi,fun i j hr ↦ ?_⟩
  obtain ⟨hT,ha,hn⟩ := hu i j hr
  have hh : S ⊆ (D i j)ᶜ := fun _ hz h ↦
    hz (.inr (.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,h⟩⟩)))
  refine ⟨hT.restrict hh,fun _ hz ↦ ha _ (hh hz),fun z hz ↦ ?_⟩
  have := hi i z hz
  have := hi j z hz
  let F : Hom (ρ i) (σ i z) (ρ j) (σ j z) :=
    mkHom (A i j z).toLinearMap ((A i j z).isIntertwining _ _) (ha z (hh hz))
  have hne : F ≠ 0 := fun h ↦ hn z (hh hz) (DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun h v)
  exact ⟨(IsIrreducible.injective_or_eq_zero F).resolve_right hne,
    (IsIrreducible.surjective_or_eq_zero F).resolve_right hne⟩

end Langlands.HarishChandra
