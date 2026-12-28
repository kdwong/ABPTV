import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ReversingSplit
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.OneSidedSpectrum

/-! # Reflection of a positive radical into the negative radical -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet HarishChandra.Parabolic

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  (S : SplitCartan P Δ Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1650000 in
/-- Reversal in a single interior direction places all reflected generators in the radical.

Blueprint: unitary_shimura.split_radical_reflection
-/
theorem SplitCartan.reflect_radical (N M : Set g)
    (roots : ∀ Y ∈ N, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (neg : ∀ Y ∈ M, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = -((c * x (R.root h) : ℝ) : ℂ) • Y)
    (hs : Submodule.span ℂ M ⊔ Submodule.span ℂ (Set.range S.A) ⊔
      LinearMap.range P.embedding.toLinearMap = ⊤)
    (θ : End ℂ g) (hk : ∀ v ∈ LinearMap.range P.embedding.toLinearMap, θ v = v)
    (hθ : ∀ y v, θ ⁅S.A y,v⁆ = -⁅S.A y,θ v⁆) :
    Submodule.span ℂ N ≤ (Submodule.span ℂ M).comap θ := by
  obtain ⟨x,hx⟩ := restricted_interior Δ
  let D := ad ℂ g (S.A x)
  let A := Submodule.span ℂ (Set.range S.A)
  have ha : A ≤ LinearMap.ker D := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y,rfl⟩
    exact S.abelian _ (S.split x) _ (S.split y)
  have hm : Submodule.span ℂ M ≤ ⨆ z ∈ {z : ℂ | z.re < 0}, D.eigenspace z := by
    refine Submodule.span_le.mpr fun V hv ↦ ?_
    obtain ⟨i,c,hi,hc,he⟩ := neg V hv
    have hz : -((c * x (R.root i) : ℝ) : ℂ) ∈ {z : ℂ | z.re < 0} :=
      neg_neg_of_pos (mul_pos hc (restricted_strict hx hi))
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hz (End.mem_eigenspace_iff.mpr (he x)))
  have he := one_sided_spectrum D θ _ A _ (hθ x) hm (fun _ hv ↦ ha hv) hk hs
  refine Submodule.span_le.mpr fun V hv ↦ ?_
  obtain ⟨i,c,hi,hc,hw⟩ := roots V hv
  have hz : -((c * x (R.root i) : ℝ) : ℂ) ∈ {z : ℂ | z.re < 0} :=
    neg_neg_of_pos (mul_pos hc (restricted_strict hx hi))
  change θ V ∈ Submodule.span ℂ M
  rw [he]
  refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hz ?_)
  have ht := congrArg θ (hw x)
  rw [hθ,map_smul,neg_eq_iff_eq_neg,← neg_smul] at ht
  exact End.mem_eigenspace_iff.mpr ht

end Langlands.RealCoveringGroups.StandardIntegral
