import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RealWallKernel
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLevi

/-! # Pointwise fixation along the complexified wall -/

noncomputable section

open TensorProduct Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic

universe w

variable {g : Type w} {V K C m : Type*} [Group K] [Group C] [AddCommGroup V] [Module ℝ V]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {J : V →ₗ[ℝ] m}
  {f : Dual ℝ V} {u : V}

/-- Complexification of the real fixed space of the compact wall group.

Blueprint: unitary_shimura.fixed_complex_wall
-/
theorem fixed_complex_wall (L : RelativeLevi.{w} e₀ J f) (hu : f u = 1)
    (k : L.H) (z : ℂ ⊗[ℝ] V) :
    L.Q.adjoint k (L.n.b (splitExtension J z) - complexWall f z • L.n.b (J u)) =
      L.n.b (splitExtension J z) - complexWall f z • L.n.b (J u) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,zero_smul,sub_zero,map_zero]
  | tmul c v =>
    have he := L.fixed k (v - f v • u)
      (by rw [map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_self])
    rw [map_sub,map_smul,← IsScalarTower.algebraMap_smul ℂ (f v) (J u),map_sub,map_smul] at he
    rw [splitExtension_tmul,map_smul,complexWall_tmul,← smul_smul,← smul_sub,map_smul]
    exact congrArg (c • ·) he
  | add x y hx hy =>
    rw [map_add,map_add,map_add,add_smul,add_sub_add_comm,map_add,hx,hy]

end Langlands.RealCoveringGroups.StandardIntegral
