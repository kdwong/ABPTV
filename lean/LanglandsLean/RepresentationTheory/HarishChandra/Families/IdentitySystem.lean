import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardSystem
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SimpleParameter

/-! # Identity maps on copies of one family -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g E Ω : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] {P : HarishChandraPair K g}
  {τ : Representation ℂ K E}

variable [AddCommGroup Ω] [Module ℂ Ω]
  {ι J : Type*} {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ E}

set_option maxHeartbeats 1200000 in
/-- A single family repeated at any collection of indices has a constant
rational cocycle with a one-dimensional endomorphism space at a simple point.

Blueprint: harish_chandra.identity_system
-/
theorem identity_system (C : J → Finset ι) (w x : Ω) [(joint τ (σ x)).IsIrreducible]
    (h : IsGKModule P τ (σ x)) (ha : P.group.FiniteMultiplicities τ) :
    IsStandardSystem τ (fun _ ↦ σ) C w x (fun _ _ ↦ IntertwiningMap.id _) ∧
    ∀ U : Hom τ (σ x) τ (σ x), ∃! c : ℂ, U = c • IntertwiningMap.id _ := by
  have hn : IntertwiningMap.id (joint τ (σ x)) ≠ 0 := by
    have : Nontrivial E := IsSimpleModule.nontrivial
      (MonoidAlgebra ℂ (FreeMonoid (K ⊕ g))) (joint τ (σ x)).asModule
    obtain ⟨v,hv⟩ := exists_ne (0 : E)
    exact fun he ↦ hv (DFunLike.congr_fun he v)
  have hs (U : Hom τ (σ x) τ (σ x)) : ∃! c : ℂ, U = c • IntertwiningMap.id _ := by
    obtain ⟨c,hc⟩ := scalar_endomorphism P.reductive h.1 ha U
    have he : U = c • IntertwiningMap.id _ := DFunLike.ext _ _ hc
    exact ⟨c,he,fun _ hu ↦ smul_left_injective ℂ hn (hu.symm.trans he)⟩
  refine ⟨⟨?_,fun _ ↦ rfl,fun _ _ _ _ _ ↦ rfl,?_⟩,hs⟩
  · intro i j _
    refine ⟨hn,⟨Set.univ,?_,IsRegularSpecialization.identity _ _ _ _⟩,fun U _ ↦ hs U⟩
    intro y
    simp
  · refine ⟨Set.univ,fun _ _ _ ↦ IntertwiningMap.id τ,
      fun y _ _ hf ↦ hf y (Set.mem_univ y),?_,fun _ _ _ v f ↦ HasRegularValue.const (f v)⟩
    exact ⟨fun _ _ v f ↦ ⟨x,Set.mem_univ x,HasRegularValue.const (f v)⟩,
      fun _ _ _ _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,fun _ _ _ _ _ ↦ rfl⟩

end Langlands.HarishChandra
