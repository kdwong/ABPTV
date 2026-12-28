import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ComplexWalls
import LanglandsLean.RepresentationTheory.HarishChandra.Families.ComplexSplitFamily

/-! # A relative wall determined by its real kernel -/

noncomputable section

open TensorProduct Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic

variable {U H C l m : Type*} [AddCommGroup U] [Module ℝ U] [Group H] [Group C]
  [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {Q : HarishChandraPair H l} {M : HarishChandraPair C m} {n : PairEmbedding M Q}
  {J : U →ₗ[ℝ] m} {f : Dual ℝ U} {u : U}

set_option maxHeartbeats 1200000 in
/-- On each simple tensor, subtract the component transverse to the real wall.

Blueprint: unitary_shimura.real_wall_kernel
-/
theorem real_wall_kernel (hu : f u = 1)
    (hk : ∀ y, f y = 0 → ∀ Y : l, ⁅n.b (J y),Y⁆ = 0)
    (z : ℂ ⊗[ℝ] U) (Y : l) :
    ⁅n.b (splitExtension J z) - complexWall f z • n.b (J u),Y⁆ = 0 := by
  have he (y : U) : ⁅n.b (J y),Y⁆ = (f y : ℂ) • ⁅n.b (J u),Y⁆ := by
    have hh := hk (y - f y • u)
      (by rw [map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_self]) Y
    rw [map_sub,map_smul,← IsScalarTower.algebraMap_smul ℂ (f y) (J u),
      map_sub,map_smul,sub_lie,smul_lie,sub_eq_zero] at hh
    exact hh
  rw [sub_lie,smul_lie,sub_eq_zero]
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,zero_lie,map_zero,zero_smul]
  | tmul c y =>
    rw [splitExtension_tmul,map_smul,smul_lie,he,smul_smul,complexWall_tmul]
  | add x y hx hy => rw [map_add,map_add,add_lie,hx,hy,map_add,add_smul]

/-- The Cartan automorphism acts negatively on the complexified split component.

Blueprint: unitary_shimura.real_wall_kernel
-/
theorem real_cartan_extension (θ : l ≃ₗ⁅ℂ⁆ l) (ha : ∀ y, θ (n.b (J y)) = -n.b (J y))
    (z : ℂ ⊗[ℝ] U) : θ (n.b (splitExtension J z)) = -n.b (splitExtension J z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,neg_zero]
  | tmul c y => rw [splitExtension_tmul,map_smul,map_smul,ha,smul_neg]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,neg_add]

end Langlands.RealCoveringGroups.StandardIntegral
