import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.PointVariation
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CoadjointCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.KillingCoordinates

/-! # The tangent relation on a semisimple orbit closure -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module Polynomial

namespace Langlands.HarishChandra.Orbit

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  (P : HarishChandraPair K g) (a : g)

private def compactEquiv (k : K) : g ≃ₗ⁅ℂ⁆ g :=
    { toLinearMap := P.adjoint k
      invFun := P.adjoint k⁻¹
      left_inv := fun v ↦ by
        change P.adjoint k⁻¹ (P.adjoint k v) = v
        rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
      right_inv := fun v ↦ by
        change P.adjoint k (P.adjoint k⁻¹ v) = v
        rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
      map_lie' := fun {_ _} ↦ P.map_lie k _ _ }

attribute [local instance 100] LieRing.ofAssociativeRing

set_option quotPrecheck false
local notation "R" => coadjoint P (killingForm ℂ g a)

set_option backward.isDefEq.respectTransparency false in
/-- Every complex point induces a functional represented by the Killing form.

Blueprint: harish_chandra.killing_orbit
-/
theorem killing_point (u : coordinateRing R →ₐ[ℂ] ℂ) :
    ∃ b : g, ∀ X, u (coordinateMap R X) = killingForm ℂ g b X := by
  have := P.finite
  let B := killingForm ℂ g
  let f := u.toLinearMap.comp (coordinateMap R)
  have h : f ∈ LinearMap.range B.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro Y hY
    have he : coordinateMap R Y = 0 := by
      refine Subtype.ext (funext fun k ↦ ?_)
      let v := compactEquiv P k
      have h' := killingForm_of_equiv_apply v Y (P.adjoint k⁻¹ a)
      change B (P.adjoint k Y) (P.adjoint k (P.adjoint k⁻¹ a)) = B Y (P.adjoint k⁻¹ a) at h'
      rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply,
        show B Y = 0 from hY,LinearMap.zero_apply] at h'
      exact (LieModule.traceForm_comm ℂ g g a (P.adjoint k Y)).trans h'
    change u (coordinateMap R Y) = 0
    rw [he,map_zero]
  obtain ⟨l,hl⟩ := h
  obtain ⟨b,rfl⟩ := (Module.evalEquiv ℂ g).surjective l
  exact ⟨b,fun X ↦ (LinearMap.congr_fun hl X).symm.trans
    (LieModule.traceForm_comm ℂ g g X b)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- A coordinate annihilating all infinitesimal directions of the ambient orbit
at a point is zero to second order there.

Blueprint: harish_chandra.killing_orbit
-/
theorem killing_relation [HasCentralRadical ℂ g] (ha : (ad ℂ g a).IsSemisimple)
    (u : coordinateRing R →ₐ[ℂ] ℂ) (X : g)
    (hx : ∀ Y : g, u (coordinateMap R ⁅Y,X⁆) = 0) :
    centered R u X ∈ second (centered R u) := by
  have := P.finite
  obtain ⟨b,hb⟩ := killing_point P a u
  let T := fun k : K ↦ ad ℂ g (P.adjoint k⁻¹ a)
  let B := ad ℂ g b
  let v := compactEquiv P
  have hf (Y : g) (k : K) :
      killingForm ℂ g (P.adjoint k⁻¹ a) Y - killingForm ℂ g b Y = centered R u Y k := by
    have he := killingForm_of_equiv_apply (v k) (P.adjoint k⁻¹ a) Y
    change killingForm ℂ g (P.adjoint k (P.adjoint k⁻¹ a)) (P.adjoint k Y) =
      killingForm ℂ g (P.adjoint k⁻¹ a) Y at he
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at he
    rw [← he,← hb]
    rfl
  have hd (l : Dual ℂ (End ℂ g)) : ∃ Y, ∀ k, l (T k - B) = centered R u Y k := by
    obtain ⟨Y,hY⟩ := ad_functional l
    exact ⟨Y,fun k ↦ by unfold T B; rw [map_sub,hY,hY,hf]⟩
  have hz : ⁅b,X⁆ ∈ center ℂ g := by
    rw [← radical_eq_center]
    refine killingCompl_top_le_radical ℂ g ((LieIdeal.mem_killingCompl ℂ g ⊤).mpr ?_)
    intro Y _
    rw [killingForm,LieModule.traceForm_comm,LieModule.traceForm_apply_lie_apply,
      ← lie_skew X Y,map_neg]
    exact neg_eq_zero.mpr ((hb _).symm.trans (hx _))
  have hc : ad ℂ g X * B = B * ad ℂ g X := by
    have hh : ⁅B,ad ℂ g X⁆ = 0 := by
      rw [← LieHom.map_lie,← LieHom.mem_ker,ad_ker_eq_self_module_ker,self_module_ker_eq_center]
      exact hz
    exact (sub_eq_zero.mp hh).symm
  have he : centered R u X = (fun k ↦ LinearMap.trace ℂ g (ad ℂ g X * (T k - B))) := by
    funext k
    rw [← hf,LinearMap.trace_mul_comm,sub_mul,map_sub]
    rfl
  rw [he]
  refine point_variation R u T B hd (minpoly ℂ (ad ℂ g a))
    (PerfectField.separable_iff_squarefree.mpr ha.minpoly_squarefree) ?_
    ((LinearMap.trace ℂ g).comp (LinearMap.mulLeft ℂ (ad ℂ g X))) ?_
  · intro k
    have ht : T k = (v k⁻¹).toLinearEquiv.conjAlgEquiv ℂ (ad ℂ g a) :=
      (LieAlgebra.conj_ad_apply (v k⁻¹) a).symm
    rw [ht,aeval_algHom_apply,minpoly.aeval,map_zero]
  · intro y
    change LinearMap.trace ℂ g (ad ℂ g X * (y*B)) = LinearMap.trace ℂ g (ad ℂ g X * (B*y))
    rw [LinearMap.trace_mul_cycle',← mul_assoc,← hc,mul_assoc]

end Langlands.HarishChandra.Orbit
