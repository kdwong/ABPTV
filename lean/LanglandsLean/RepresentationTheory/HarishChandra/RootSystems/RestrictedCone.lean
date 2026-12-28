import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawa
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartanMaximum

/-! # The cone condition for regular split elements -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {S : SplitCartan P Δ Z} {N M : Set g} (B : RestrictedIwasawa S N M)
  {x y : Dual ℝ U}

variable [HasCentralRadical ℂ g]

include B

set_option maxHeartbeats 1700000 in
/-- The compact maximum gives the sign of all the split coefficients at once.

Blueprint: unitary_shimura.restricted_cone
-/
theorem RestrictedIwasawa.coefficients (hx : ∀ j ∈ Δ.support, 0 < x (R.root j)) :
    ∃ b c, IsIwasawaExpansion P N (fun j : Δ.support ↦ -S.A (R.coroot' j)) Z
      (S.A x) (S.A x) b c ∧
      (∀ k j, 0 ≤ (P.group.point (S.compact.a k) (b j)).re ∧
        (P.group.point (S.compact.a k) (b j)).im = 0) ∧
      ∀ k j, (P.group.point (S.compact.a k) (c j)).im = 0 := by
  obtain ⟨b,c,hb,hs,hr⟩ := iwasawa_projection (P := P) (H := fun j : Δ.support ↦ -S.A (R.coroot' j)) (Z := Z)
    (fun i ↦ -killingForm ℂ g (S.A (S.d i))) B.r B.expansion (S.A x) (S.A x)
  refine ⟨b,c,hb,?_,?_⟩
  · intro k i
    rw [hs,LinearMap.neg_apply,map_sub,neg_sub]
    refine ⟨sub_nonneg.mpr (S.maximum x hx i k),?_⟩
    rw [Complex.sub_im,S.metric,Complex.ofReal_im,S.real,sub_zero]
  intro k j
  have hz : (B.r j (S.A x)).im = 0 := by
    simpa using B.real x 1 j
  rw [hr,map_sub,Complex.sub_im,B.real,hz,sub_zero]

end Langlands.RealCoveringGroups.StandardIntegral
