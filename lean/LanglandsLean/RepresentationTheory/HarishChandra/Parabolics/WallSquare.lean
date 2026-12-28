import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallFunctional

/-! # Normalizing the inner grading with the two Killing forms -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m Ω : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e : PairEmbedding M P} {A : Ω →ₗ[ℂ] m}

variable {H l : Type*} [Group H] [LieRing l] [LieAlgebra ℂ l]
  {Q : HarishChandraPair H l} {e₀ : PairEmbedding M P}
  {j : PairEmbedding Q P} {n : PairEmbedding M Q} {α : Dual ℂ Ω}

namespace WallDirection

variable (W : WallDirection j n A α)

/-- Restricted invariance of the ambient Killing form removes the central part.

Blueprint: harish_chandra.wall_square
-/
theorem square (z : Ω) :
    killingForm ℂ g (j.b (n.b (A z))) (j.b (n.b W.b)) = α z * (W.p : ℂ) := by
  let c := n.b (A z) - α z • n.b W.b
  let F := (killingForm ℂ g (j.b c)).comp j.b.toLinearMap
  have hf (X Y : l) : F ⁅X,Y⁆ = 0 := by
    change killingForm ℂ g (j.b (n.b (A z) - α z • n.b W.b)) (j.b ⁅X,Y⁆) = 0
    rw [j.b.map_lie,killingForm,← LieModule.traceForm_apply_lie_apply,
      ← j.b.map_lie,W.transverse,map_zero,map_zero,LinearMap.zero_apply]
  have he := annihilates_derived hf _ W.derived
  change killingForm ℂ g (j.b (n.b (A z) - α z • n.b W.b)) (j.b (n.b W.b)) = 0 at he
  rwa [map_sub,map_smul,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    W.ambient,smul_eq_mul,sub_eq_zero] at he

/-- Positive ratio of the two Killing forms on the relative split line.

Blueprint: harish_chandra.wall_square
-/
theorem scaled (z : Ω) :
    0 < W.p / W.q ∧ killingForm ℂ g (j.b (n.b (A z))) (j.b (n.b W.b)) =
      α z * killingForm ℂ l (n.b (((W.p / W.q : ℝ) : ℂ) • W.b)) (n.b W.b) := by
  refine ⟨div_pos W.pos W.pos',?_⟩
  rw [W.square,map_smul,map_smul,LinearMap.smul_apply,W.inner,smul_eq_mul,Complex.ofReal_div,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr W.pos'.ne')]

end WallDirection

end Langlands.HarishChandra.Parabolic
