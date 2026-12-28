import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.KillingCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation

/-! # Adjoint coordinates on a compact invariant complement -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] (P : HarishChandraPair K g)

/-- Conjugacy of adjoint endomorphisms.

Blueprint: harish_chandra.osborne_killing
-/
theorem adjoint_conjugate (k : K) (X : g) :
    ad ℂ g (P.adjoint k X) = P.adjoint k * ad ℂ g X * P.adjoint k⁻¹ := by
  refine LinearMap.ext fun Y ↦ ?_
  change ⁅P.adjoint k X,Y⁆ = P.adjoint k ⁅X,P.adjoint k⁻¹ Y⁆
  rw [P.map_lie,← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]

/-- The compact action preserves the Killing form.

Blueprint: harish_chandra.osborne_killing
-/
theorem killing_transport (k : K) (X Y : g) :
    killingForm ℂ g X (P.adjoint k Y) = killingForm ℂ g (P.adjoint k⁻¹ X) Y := by
  have := P.finite
  let e : g ≃ₗ⁅ℂ⁆ g :=
    { toLinearMap := P.adjoint k
      invFun := P.adjoint k⁻¹
      left_inv := fun v ↦ by
        change P.adjoint k⁻¹ (P.adjoint k v) = v
        rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
      right_inv := fun v ↦ by
        change P.adjoint k (P.adjoint k⁻¹ v) = v
        rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
      map_lie' := fun {_ _} ↦ P.map_lie k _ _ }
  have hh := killingForm_of_equiv_apply e (P.adjoint k⁻¹ X) Y
  change killingForm ℂ g (P.adjoint k (P.adjoint k⁻¹ X)) (P.adjoint k Y) = _ at hh
  rwa [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at hh

set_option maxHeartbeats 820000 in
/-- Choose an invariant complement to the right radical of the Killing
form and represent each coordinate of the adjoint action in it.

Blueprint: harish_chandra.osborne_killing
-/
theorem killing_complement [HasCentralRadical ℂ g] :
    ∃ M : Submodule ℂ g, (∀ k, M ≤ M.comap (P.adjoint k)) ∧
      (∀ Y ∈ M, (∀ X, killingForm ℂ g X Y = 0) → Y = 0) ∧
      ∀ l : Dual ℂ (End ℂ g), ∃ Y ∈ M, ∀ X, l (ad ℂ g X) = killingForm ℂ g X Y := by
  have := P.finite
  let B := killingForm ℂ g
  let Z : Subrepresentation P.adjoint :=
    { toSubmodule := LinearMap.ker B.flip
      apply_mem_toSubmodule := fun k Y hY ↦ by
        change B.flip (P.adjoint k Y) = 0
        refine LinearMap.ext fun X ↦ (killing_transport P k X Y).trans ?_
        exact LinearMap.congr_fun (show B.flip Y = 0 from hY) _ }
  obtain ⟨p,hp⟩ := equivariant_retraction (P.rational.semisimple P.reductive) Z
  refine ⟨LinearMap.ker p.toLinearMap,?_,?_,?_⟩
  · intro k v hv
    change p (P.adjoint k v) = 0
    rw [p.isIntertwining,show p v = 0 from hv,map_zero]
  · intro Y hY h
    have hm : Y ∈ Z.toSubmodule := show B.flip Y = 0 from LinearMap.ext h
    exact congrArg Subtype.val ((hp ⟨Y,hm⟩).symm.trans hY)
  intro l
  obtain ⟨Y,hY⟩ := Orbit.ad_functional l
  refine ⟨Y - (p Y).val,?_,fun X ↦ ?_⟩
  · change p (Y - (p Y).val) = 0
    rw [map_sub,hp,sub_self]
  have he : B X (p Y).val = 0 :=
    LinearMap.congr_fun (show B.flip (p Y).val = 0 from (p Y).property) X
  rw [map_sub,show killingForm ℂ g X (p Y).val = 0 from he,sub_zero,hY]

end Langlands.HarishChandra.Osborne
