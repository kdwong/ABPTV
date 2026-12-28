import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteProjection
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # Finite generating spaces made of full isotypic components -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}

set_option maxHeartbeats 680000 in
/-- One finite-dimensional generating subspace is preserved by all
compact endomorphisms as well as the compact Lie algebra.

Blueprint: harish_chandra.osborne_generators
-/
theorem stable_generators (h : IsHarishChandraModule P ρ σ) :
    ∃ W : Submodule ℂ V, Module.Finite ℂ W ∧
      (∀ L : Submodule ℂ V, W ≤ L → (∀ X, L ≤ L.comap (σ X)) → L = ⊤) ∧
      (∀ X, W ≤ W.comap (σ (P.embedding X))) ∧
      ∀ T : End ℂ V, (∀ k, T * ρ k = ρ k * T) → W ≤ W.comap T := by
  classical
  obtain ⟨S,hs,hg⟩ := (lie_generation_iff σ).mp h.2.2
  let _ := hs.fintype
  choose U hu hm _ hp using fun v : S ↦ finite_projection P.reductive h.1.1 h.2.1 v.val 0
  let W := ⨆ v : S, (U v).toSubmodule
  have hw : Module.Finite ℂ W := by unfold W; infer_instance
  have hk (k : K) : W ≤ W.comap (ρ k) :=
    iSup_le fun v x hx ↦ (le_iSup (fun t ↦ (U t).toSubmodule) v)
      ((U v).apply_mem_toSubmodule k hx)
  refine ⟨W,hw,fun L hL ↦ hg L ?_,?_,?_⟩
  · intro v hv
    exact hL ((le_iSup (fun t ↦ (U t).toSubmodule) ⟨v,hv⟩) (hm ⟨v,hv⟩))
  · intro X v hv
    apply (Submodule.Quotient.mk_eq_zero W).mp
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
    obtain ⟨a,ha,he⟩ := h.1.2.2 X v (f.comp W.mkQ)
    have hz : a = 0 := P.group.separates fun k ↦ by
      rw [ha,LinearMap.comp_apply,Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero W).mpr (hk k hv),map_zero,map_zero]
    exact he.symm.trans (hz ▸ map_zero _)
  · intro T ht
    let r : ρ.IntertwiningMap ρ := ⟨T,ht⟩
    refine iSup_le fun v x hx ↦ ?_
    obtain ⟨p,he,hp'⟩ := hp v
    have he' : (p (r x)).val = T x := by rw [← hp' r,show p x = ⟨x,hx⟩ from he ⟨x,hx⟩]; rfl
    exact (le_iSup (fun t ↦ (U t).toSubmodule) v)
      (show T x ∈ (U v).toSubmodule from he' ▸ (p (r x)).property)

end Langlands.HarishChandra.Osborne
