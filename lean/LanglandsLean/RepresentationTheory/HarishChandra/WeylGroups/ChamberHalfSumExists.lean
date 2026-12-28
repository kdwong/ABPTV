import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawa
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalProjection
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.HalfSumExists

/-! # The half trace in the minimal radical of the inducing Levi -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p q u : Type*} [Group H] [Group K]
  [LieRing q] [LieAlgebra ℂ q] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {B : Splitting e q} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}
  {N' M' : Set g} (ho : Opposite A B a) (W : RestrictedIwasawa S N' M')
  (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
  (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ M')

include ho W hA hi

omit [Fintype ι] in
set_option maxHeartbeats 1350000 in
/-- Projecting ambient restricted root vectors to the Levi gives a homogeneous
spanning family with real weights.

Blueprint: unitary_shimura.chamber_half_sum_exists
-/
theorem CartanChamber.exists_unique_half_sum :
    ∃! ρ, IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρ := by
  have := Q.finite
  obtain ⟨r,hr,h₀,_,he⟩ := ho.radical_projection
  have h : Submodule.span ℂ (r '' M') = Submodule.span ℂ N := by
    rw [← Submodule.map_span,← hi,C.hi,Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨Y,hY | ⟨V,hV,rfl⟩,rfl⟩
      · rw [h₀ Y hY]
        exact Submodule.zero_mem _
      · rw [hr]
        exact Submodule.subset_span hV
    · intro Y hY
      exact ⟨e.b Y,Or.inr ⟨Y,hY,rfl⟩,hr Y⟩
  refine Parabolic.exists_unique_half_sum (fun y ↦ C.H₀ (y,0)) h ?_
  rintro _ ⟨Y,hY,rfl⟩
  rw [W.opposite] at hY
  obtain ⟨j,rfl⟩ := hY
  refine ⟨W.γ j.val,fun y ↦ ?_⟩
  have ha : e.b (C.H₀ (y,0)) = -S.A y := by rw [hA,neg_neg]
  rw [← he,ha,neg_lie,W.weights,neg_smul,neg_neg,map_smul]

end Langlands.RealCoveringGroups.StandardIntegral
