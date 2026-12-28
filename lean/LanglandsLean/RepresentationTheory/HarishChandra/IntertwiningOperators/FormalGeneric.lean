import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalEquation
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.ShiftFunctional
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.SequenceOperator

/-! # Numerical intertwiners from a formal solution -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra.Formal

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {G : ComplexAffineGroup K}
  {g : Type*} [LieRing g] [LieAlgebra ℂ g]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V} {δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ W}
  {F : ℕ → IntertwiningMap ρ τ}

set_option maxHeartbeats 1000000 in
/-- A nonzero formal constant coefficient gives nonzero intertwiners
off a countable subset of the spectral line.

Blueprint: harish_chandra.formal_generic
-/
theorem generic_morphism (hr : G.IsReductive) (hv : G.IsRational ρ)
    (ha : G.FiniteMultiplicities τ)
    {s : Set V} (hs : s.Countable) (ht : Submodule.span ℂ s = ⊤)
    (hσ : ∀ z X v, σ z X v = σ 0 X v + z • (σ 1 X - σ 0 X) v)
    (hδ : ∀ z X w, δ z X w = δ 0 X w + z • (δ 1 X - δ 0 X) w)
    (h : IsFormalHom σ δ F) (hn : F 0 ≠ 0) :
    ∃ S : Set ℂ, S.Countable ∧ ∀ z ∉ S, ∃ T : Hom ρ (σ z) τ (δ z), T ≠ 0 := by
  obtain ⟨v,f,hf⟩ : ∃ v, ∃ f : Dual ℂ W, f (F 0 v) ≠ 0 := by
    by_contra! hh
    exact hn (DFunLike.ext _ _ fun v ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (hh v))
  obtain ⟨t,hc,hm⟩ := coefficient_span hr hv ha F hs ht
  obtain ⟨S,hS,he⟩ := specializing_functional (d := fun n ↦ f (F n v)) hf hc
  refine ⟨S,hS,fun z hz ↦ ?_⟩
  obtain ⟨φ,h₀,hφ⟩ := he z hz
  obtain ⟨T,hT⟩ := sequence_operator hr hv ha F φ
  have hd := specialized_equation h z (hσ z) (hδ z) φ (fun u g ↦ hφ _ (hm u g)) T hT
  refine ⟨mkHom T.toLinearMap (T.isIntertwining _ _) hd,fun hzero ↦ ?_⟩
  have hz' : T v = 0 := DFunLike.congr_fun hzero v
  have ho := (hT v f).trans h₀
  rw [hz',map_zero] at ho
  exact zero_ne_one ho

end Langlands.HarishChandra.Formal
