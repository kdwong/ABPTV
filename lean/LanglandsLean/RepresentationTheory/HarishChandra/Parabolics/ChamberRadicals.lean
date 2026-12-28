import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SplitRadicals
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviRadicalSpan

/-! # The two opposite minimal radicals in a common Levi -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ w₁ κ γ ε

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p q u : Type*} [Group H] [Group K]
  [LieRing q] [LieAlgebra ℂ q] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {B : Splitting e q} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N M : Set l} {u' : Type*} [LieRing u'] [LieAlgebra ℂ u'] {i' : u' →ₗ⁅ℂ⁆ g}

variable (C : CartanChamber.{w₀} b J A a i N)
  (F : CartanChamber.{w₁} b J B (-a) i' M)
include C F

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}
  {N' M' : Set g} (ho : Opposite A B a) (W : RestrictedIwasawa S N' M')
  (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
  (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ M')
  (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ N')

include ho W hA hi hi'

omit [Fintype ι] in
set_option maxHeartbeats 820000 in
/-- The projection of the two ambient decompositions contains the entire Levi.

Blueprint: unitary_shimura.chamber_radicals
-/
theorem CartanChamber.levi_span_opposites :
    Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
      (⨅ y, LinearMap.ker (ad ℂ l (C.H₀ (y,0)))) = ⊤ := by
  refine ho.levi_radical_span (fun y ↦ C.H₀ (y,0)) C.x C.h₀ ?_
  have hc (y) : LinearMap.ker (ad ℂ g (e.b (C.H₀ (y,0)))) =
      LinearMap.ker (ad ℂ g (S.A y)) := by
    rw [hA,map_neg,LinearMap.ker_neg]
  rw [← C.hi,← F.hi,hi,hi',sup_comm (Submodule.span ℂ M'),iInf_congr hc]
  exact W.split_radicals

end Langlands.RealCoveringGroups.StandardIntegral
