import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallPointwise
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallFunctional

/-! # The component group and the outer character -/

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

set_option maxHeartbeats 1600000 in
/-- Only the central wall directions must be fixed by every component.

Blueprint: harish_chandra.wall_character_invariance
-/
theorem WallDirection.character_invariance [HasCentralRadical ℂ l]
    (W : WallDirection j n A α) (z : Ω) (c r : ℂ) (F : Dual ℂ l)
    (hf : ∀ X, F X = killingForm ℂ g (j.b (n.b (A z))) (j.b X) -
      c * killingForm ℂ l (n.b (r • W.b)) X)
    (hd : ∀ X ∈ derivedSeries ℂ l 1, F X = 0)
    (hk : ∀ k, Q.adjoint k (n.b (A z) - α z • n.b W.b) = n.b (A z) - α z • n.b W.b)
    (k : H) (X : l) : F (Q.adjoint k X) = F X := by
  have := Q.finite
  have he (Y : l) (hy : Y ∈ center ℂ l) :
      F Y = killingForm ℂ g (j.b (n.b (A z) - α z • n.b W.b)) (j.b Y) := by
    have hz : killingForm ℂ l (n.b (r • W.b)) Y = 0 := by
      have ha : ad ℂ l Y = 0 := LinearMap.ext fun T ↦ by
        change ⁅Y,T⁆ = 0
        rw [← lie_skew,show ⁅T,Y⁆ = 0 from hy _,neg_zero]
      change LinearMap.trace ℂ l (ad ℂ l _ * ad ℂ l Y) = 0
      rw [ha,mul_zero,map_zero]
    have hg : killingForm ℂ g (j.b (n.b W.b)) (j.b Y) = 0 := by
      rw [killingForm,LieModule.traceForm_comm]
      apply annihilates_derived (f := (killingForm ℂ g (j.b Y)).comp j.b.toLinearMap) _ _ W.derived
      intro T U
      change killingForm ℂ g (j.b Y) (j.b ⁅T,U⁆) = 0
      rw [j.b.map_lie,killingForm,← LieModule.traceForm_apply_lie_apply,← j.b.map_lie,
        ← lie_skew,show ⁅T,Y⁆ = 0 from hy T,neg_zero,map_zero,map_zero,LinearMap.zero_apply]
    rw [hf,hz,mul_zero,sub_zero,map_sub,map_smul,map_sub,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,hg,smul_zero,sub_zero]
  obtain ⟨Y,hy,U,hu,rfl⟩ := TauCeti.exists_mem_center_add_mem_derivedSeries ℂ l X
  rw [map_add,map_add,map_add,hd _ (Osborne.derived_compact Q k U hu),hd _ hu,
    he _ (central_compact (Q := Q) k Y hy),he _ hy,← j.equivariant,Osborne.killing_transport,
    ← map_inv,j.equivariant,hk]

end Langlands.HarishChandra.Parabolic
