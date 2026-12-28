import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawa
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalKilling
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling

/-! # Separation by fundamental weights in an Iwasawa decomposition -/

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
  [R.IsRootSystem]

include B

set_option maxHeartbeats 1100000 in
/-- The centralizer of the split component is orthogonal to the positive radical.

Blueprint: unitary_shimura.split_orthogonality
-/
theorem RestrictedIwasawa.radical_orthogonal {W' : g}
    (h : ∀ x, ⁅W',S.A x⁆ = 0) {Y : g} (hY : Y ∈ Submodule.span ℂ N) :
    killingForm ℂ g W' Y = 0 :=
  S.radical_killing B.roots h hY

set_option maxHeartbeats 1850000 in
/-- Fundamental weight coordinates separate commuting directions in the derived noncompact part.

Blueprint: unitary_shimura.split_orthogonality
-/
theorem RestrictedIwasawa.separates [HasCentralRadical ℂ g] {V : g}
    (hp : V ∈ S.p) (hd : V ∈ derivedSeries ℂ g 1)
    (ha : ∀ x, ⁅V,S.A x⁆ = 0)
    (h : ∀ i, killingForm ℂ g (S.A (S.d i)) V = 0) : V = 0 := by
  have := P.finite
  have hc (X Y : g) : killingForm ℂ g X Y = killingForm ℂ g Y X := by
    rw [killingForm,LieModule.traceForm_comm]
  have hs (x) : killingForm ℂ g V (S.A x) = 0 := by
    have hv (u) : ⁅S.A x,S.A u⁆ = 0 := S.abelian _ (S.split x) _ (S.split u)
    obtain ⟨W',hW,he⟩ := B.expansion V
    have h₀ := B.radical_orthogonal hv hW
    rw [hc,he]
    simp only [h,neg_zero,zero_smul,Finset.sum_const_zero,add_zero,map_sub,map_sum,
      map_smul,h₀,S.orthogonal _ (S.sub (S.split x)),smul_zero,sub_zero]
  apply Osborne.derived_separation _ hd
  intro Y
  obtain ⟨W',hW,he⟩ := B.expansion Y
  have h₀ := B.radical_orthogonal ha hW
  rw [hc,he]
  simp only [map_sub,map_add,map_sum,map_smul,map_neg,h₀,hs,S.orthogonal _ hp,
    neg_zero,smul_zero,Finset.sum_const_zero,add_zero,sub_zero]

end Langlands.RealCoveringGroups.StandardIntegral
