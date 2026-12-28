import LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.Noetherian
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation

/-! # Chain conditions for the joint action -/

noncomputable section

open Langlands.RealCoveringGroups UniversalEnvelopingAlgebra Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- Finite generation over the Lie algebra gives the ascending chain condition.

Blueprint: harish_chandra.joint_chains
-/
theorem joint_noetherian {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [Module.Finite ℂ g] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hg : IsFinitelyGeneratedLieAction σ) :
    WellFounded ((· > ·) : Subrepresentation (joint ρ σ) → _ → Prop) := by
  let R := UniversalEnvelopingAlgebra ℂ g
  let a := lift ℂ σ
  let : Module R V := Module.compHom V a.toRingHom
  have : IsScalarTower ℂ R V := ⟨fun c u v ↦ LinearMap.congr_fun (map_smul a c u) v⟩
  have : Module.Finite R V := hg
  have := enveloping_noetherian g
  let F (S : Subrepresentation (joint ρ σ)) : Submodule R V :=
    { S.toSubmodule.toAddSubmonoid with
      smul_mem' := fun r v hv ↦
        TauCeti.UniversalEnvelopingAlgebra.smul_mem_of_forall_ι_smul_mem
          (P := S.toSubmodule) (fun X w hw ↦ by
            change lift ℂ σ (ι ℂ X) w ∈ S
            rw [lift_ι_apply]
            exact S.apply_mem_toSubmodule (FreeMonoid.of (.inr X)) hw) r v hv }
  exact Subrelation.wf (fun {x y} h ↦ show F x > F y from ⟨h.le, fun ht ↦ h.not_ge ht⟩) (InvImage.wf F wellFounded_gt)

set_option backward.isDefEq.respectTransparency false in
/-- The restricted dual separates strict inclusions, so finite generation
of the dual gives the descending chain condition on the original module.

Blueprint: harish_chandra.joint_chains
-/
theorem joint_artinian {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [Module.Finite ℂ g] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    {P : HarishChandraPair K g} (h : IsGKModule P ρ σ)
    (hg : IsFinitelyGeneratedLieAction (dualLie h)) :
    WellFounded ((· < ·) : Subrepresentation (joint ρ σ) → _ → Prop) := by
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
  exact Subrelation.wf (fun {x y} ↦ ha x y) (InvImage.wf D (joint_noetherian (dual ρ) hg))

end Langlands.HarishChandra
