import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RegularDirection
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.KillingCoordinates

/-! # Regularity of the Killing direction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {ν : ℂ → LieCharacter ℂ l} {η : Dual ℂ g}

  {a : l} (ho : Opposite A B a)

include ho

/-- On a parabolic, an invariant linear direction comes from its restriction to the Levi.

Blueprint: harish_chandra.killing_direction
-/
theorem Opposite.parameter {b : g} (hb : ⁅b,e.b a⁆ = 0)
    (hl : ∀ X, killingForm ℂ g b (e.b X) = ν 1 X - ν 0 X) (Y : p) :
    killingForm ℂ g b (A.j Y) = ν 1 (A.r Y) - ν 0 (A.r Y) := by
  let T := (killingForm ℂ g b).comp A.j.toLinearMap
  have hk : LinearMap.ker A.r.toLinearMap ≤ LinearMap.ker T := by
    refine ho.positive.trans (Submodule.span_le.mpr ?_)
    rintro Z ⟨_,c,hc,hz⟩
    have h := LieModule.traceForm_apply_lie_apply ℂ g g b (e.b a) (A.j Z)
    rw [hb,map_zero,LinearMap.zero_apply,← A.jt,← A.j.map_lie,hz,map_smul,map_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')
  have h : killingForm ℂ g b (A.j (Y - A.t (A.r Y))) = 0 :=
    hk (by change A.r (Y - A.t (A.r Y)) = 0; rw [map_sub,A.rt,sub_self])
  rw [map_sub,A.jt,map_sub,hl] at h
  exact sub_eq_zero.mp h

set_option maxHeartbeats 550000 in
/-- The functional of the grading element furnishes a regular direction.

Blueprint: harish_chandra.killing_direction
-/
theorem Opposite.killing_direction [HasCentralRadical ℂ g]
    (hl : ∀ X, killingForm ℂ g (e.b a) (e.b X) = ν 1 X - ν 0 X)
    (hk : ∀ Z, killingForm ℂ g (e.b a) (P.embedding Z) = 0) :
    IsRegularDirection A B ν (killingForm ℂ g (e.b a)) := by
  have := P.finite
  refine ⟨ho.parameter (lie_self _) hl,ho.symm.parameter ?_ hl,hk,?_⟩
  · rw [map_neg,lie_neg,lie_self,neg_zero]
  intro Y hY
  have h : ⁅e.b a,Y⁆ ∈ center ℂ g := by
    rw [← radical_eq_center]
    apply killingCompl_top_le_radical ℂ g
    refine (LieIdeal.mem_killingCompl ℂ g ⊤).mpr fun X _ ↦ ?_
    rw [killingForm,LieModule.traceForm_comm,LieModule.traceForm_apply_lie_apply]
    exact hY X
  have hz : ad ℂ g ⁅e.b a,Y⁆ = 0 := by
    rw [← LieHom.mem_ker,ad_ker_eq_self_module_ker,self_module_ker_eq_center]
    exact h
  have hy : Y ∈ (ad ℂ g (e.b a)).eigenspace 0 := by
    rw [← ho.semisimple.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
      End.mem_maxGenEigenspace]
    refine ⟨2,?_⟩
    rw [zero_smul,sub_zero,pow_two,End.mul_apply,ad_apply,ad_apply,← lie_skew (e.b a) ⁅e.b a,Y⁆]
    change -(ad ℂ g ⁅e.b a,Y⁆ (e.b a)) = 0
    rw [hz,LinearMap.zero_apply,neg_zero]
  rw [End.mem_eigenspace_iff,zero_smul,ad_apply] at hy
  exact (ho.centralizer Y).mp hy

end Langlands.HarishChandra.Parabolic
