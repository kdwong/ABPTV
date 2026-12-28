import LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteSubmodule
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.JointChains

/-! # From chain conditions to finite generation -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  (h : IsGKModule P ρ σ)

include h in
/-- The ascending chain condition implies finite generation over the
enveloping algebra.

Blueprint: harish_chandra.joint_generation
-/
theorem finite_of_noetherian (ha : P.group.FiniteMultiplicities ρ)
    (hn : WellFounded ((· > ·) : Subrepresentation (joint ρ σ) → _ → Prop)) :
    IsFinitelyGeneratedLieAction σ := by
  classical
  let L := {U : Subrepresentation (joint ρ σ) | ∃ S : Set V, S.Finite ∧ S ⊆ U ∧
    ∀ T : Subrepresentation (joint ρ σ), S ⊆ T → U ≤ T}
  obtain ⟨U,⟨S,hs,_,hm⟩,hU⟩ := hn.has_min L
    ⟨⊥,∅,Set.finite_empty,Set.empty_subset _,fun _ _ ↦ bot_le⟩
  have := hs.to_subtype
  choose R hr hf using fun v : S ↦ h.1.1 v.val
  refine finite_generation_of_components h R hf fun B hB ↦ top_unique fun v _ ↦ ?_
  obtain ⟨T,ht,hT,_⟩ := finite_submodule h ha (insert v S) (hs.insert v)
  have hut := hm T (fun _ hw ↦ ht (Set.mem_insert_of_mem _ hw))
  have htu : T ≤ U := by
    by_contra hh
    exact hU T ⟨insert v S,hs.insert v,ht,hT⟩ (show T > U from ⟨hut,hh⟩)
  have hub := hm B (fun w hw ↦ hB ⟨w,hw⟩ (hr ⟨w,hw⟩))
  exact hub (htu (ht (Set.mem_insert _ _)))

set_option backward.isDefEq.respectTransparency false in
/-- The annihilator in the restricted dual takes an increasing chain
to a decreasing chain and detects strict inclusions.

Blueprint: harish_chandra.joint_generation
-/
theorem noetherian_of_dual_artinian
    (hw : WellFounded ((· < ·) : Subrepresentation (joint (dual ρ) (dualLie h)) → _ → Prop)) :
    WellFounded ((· > ·) : Subrepresentation (joint ρ σ) → _ → Prop) := by
  let F := (finitePart ρ.dual).toSubmodule
  let D : Subrepresentation (joint ρ σ) → Subrepresentation (joint (dual ρ) (dualLie h)) :=
    fun C ↦ ⟨C.toSubmodule.dualAnnihilator.comap F.subtype,fun w f hf ↦
      (Submodule.mem_dualAnnihilator _).mpr
        (dual_annihilator_stable h C f ((Submodule.mem_dualAnnihilator _).mp hf) w)⟩
  have ha (B C : Subrepresentation (joint ρ σ)) (hb : B < C) : D B > D C := by
    refine ⟨fun f hf ↦ ?_,fun he ↦ hb.not_ge fun x hx ↦ ?_⟩
    · exact (Submodule.mem_dualAnnihilator _).mpr fun v hv ↦
        (Submodule.mem_dualAnnihilator _).mp hf v (hb.le hv)
    by_contra hn
    obtain ⟨f,hf,hf'⟩ := exists_dual_annihilator h B hn
    have hfB : f ∈ D B := (Submodule.mem_dualAnnihilator _).mpr hf'
    exact hf ((Submodule.mem_dualAnnihilator _).mp (he hfB) x hx)
  exact Subrelation.wf (fun {x y} ↦ ha y x) (InvImage.wf D hw)

end Langlands.HarishChandra
