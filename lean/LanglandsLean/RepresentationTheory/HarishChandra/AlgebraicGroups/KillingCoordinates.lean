import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.SeparableVariation
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactSymbols
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.Unimodular
import Mathlib.Algebra.Lie.Killing

/-! # The first order relations on a semisimple compact orbit -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [HasCentralRadical ℂ g] [Module.Finite ℂ g]

/-- The Killing form represents every linear functional on the adjoint image.

Blueprint: harish_chandra.killing_coordinates
-/
theorem Orbit.ad_functional (l : Dual ℂ (End ℂ g)) :
    ∃ X, ∀ Z : g, l (ad ℂ g Z) = killingForm ℂ g Z X := by
  let B := killingForm ℂ g
  let f := l.comp (ad ℂ g).toLinearMap
  have hr : f ∈ LinearMap.range B.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro Z hZ
    have hz : Z ∈ center ℂ g := by
      rw [← radical_eq_center]
      exact killingCompl_top_le_radical ℂ g ((LieIdeal.mem_killingCompl ℂ g ⊤).mpr fun Y _ ↦
        (LieModule.traceForm_comm ℂ g g Y Z).trans (LinearMap.congr_fun (show B Z = 0 from hZ) Y))
    have ha : ad ℂ g Z = 0 := by
      rw [← LieHom.mem_ker,ad_ker_eq_self_module_ker,self_module_ker_eq_center]
      exact hz
    change l (ad ℂ g Z) = 0
    rw [ha,map_zero]
  obtain ⟨u,hu⟩ := hr
  obtain ⟨X,rfl⟩ := (Module.evalEquiv ℂ g).surjective u
  exact ⟨X,fun Z ↦ (LinearMap.congr_fun hu Z).symm⟩

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every coordinate belonging to the centralizer vanishes to second order.

Blueprint: harish_chandra.killing_coordinates
-/
theorem Parabolic.killing_quadratic (P : HarishChandraPair K g)
    (a : g) (ha : (ad ℂ g a).IsSemisimple) (Y : g) (hy : ⁅a,Y⁆ = 0) :
    let F := orbitCoordinate P (killingForm ℂ g a)
    F Y ∈ Orbit.second F := by
  let F := orbitCoordinate P (killingForm ℂ g a)
  let T := fun k : K ↦ ad ℂ g (P.adjoint k⁻¹ a)
  let A := ad ℂ g a
  let u (k : K) : g ≃ₗ⁅ℂ⁆ g :=
    { toLinearMap := P.adjoint k
      invFun := P.adjoint k⁻¹
      left_inv := fun v ↦ by
        change P.adjoint k⁻¹ (P.adjoint k v) = v
        rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
      right_inv := fun v ↦ by
        change P.adjoint k (P.adjoint k⁻¹ v) = v
        rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
      map_lie' := P.map_lie k _ _ }
  have hf (X : g) (k : K) :
      killingForm ℂ g (P.adjoint k⁻¹ a) X - killingForm ℂ g a X = F X k := by
    have he := killingForm_of_equiv_apply (u k) (P.adjoint k⁻¹ a) X
    change killingForm ℂ g (P.adjoint k (P.adjoint k⁻¹ a)) (P.adjoint k X) =
      killingForm ℂ g (P.adjoint k⁻¹ a) X at he
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at he
    exact congrArg (fun z ↦ z - killingForm ℂ g a X) he.symm
  have hd (l : Dual ℂ (End ℂ g)) : ∃ X, ∀ k, l (T k - A) = F X k := by
    obtain ⟨X,hX⟩ := Orbit.ad_functional l
    exact ⟨X,fun k ↦ by unfold T A; rw [map_sub,hX,hX,hf]⟩
  have ht (k) : ∃ v : g ≃ₗ[ℂ] g, T k = v.conjAlgEquiv ℂ A :=
    ⟨(u k⁻¹).toLinearEquiv,(LieAlgebra.conj_ad_apply (u k⁻¹) a).symm⟩
  have hc : ad ℂ g Y * A = A * ad ℂ g Y := by
    have he : ⁅A,ad ℂ g Y⁆ = 0 := by unfold A; rw [← LieHom.map_lie,hy,map_zero]
    exact (sub_eq_zero.mp he).symm
  have he : F Y = (fun k ↦ LinearMap.trace ℂ g (ad ℂ g Y * (T k - A))) := by
    funext k
    rw [← hf,LinearMap.trace_mul_comm,sub_mul,map_sub]
    rfl
  change F Y ∈ Orbit.second F
  rw [he]
  exact Orbit.semisimple_variation T A hd ha ht (ad ℂ g Y) hc

end Langlands.HarishChandra
