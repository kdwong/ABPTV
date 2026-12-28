import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalKilling
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealPositiveSpace

/-! # The real sum defining the compact projection -/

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

set_option maxHeartbeats 1750000 in
/-- The radical and split Cartan together form a conjugation-stable subspace.

Blueprint: unitary_shimura.real_minimal_sum
-/
theorem SplitCartan.real_minimal_sum (N M : Set g)
    (roots : ∀ Y ∈ N, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (neg : ∀ Y ∈ M, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = -((c * x (R.root h) : ℝ) : ℂ) • Y)
    (ht : Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
      (⨅ y, LinearMap.ker (ad ℂ g (S.A y))) = ⊤)
    {σ : g →ₗ⋆[ℂ] g} (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (ha : ∀ x, σ (S.A x) = S.A x) :
    ∀ V ∈ Submodule.span ℂ N ⊔ Submodule.span ℂ (Set.range S.A),
      σ V ∈ Submodule.span ℂ N ⊔ Submodule.span ℂ (Set.range S.A) := by
  obtain ⟨x,hx⟩ := restricted_interior Δ
  have hn (Y) (hY : Y ∈ N) : ∃ z : ℂ, 0 < z.re ∧ ⁅S.A x,Y⁆ = z • Y := by
    obtain ⟨i,c,hi,hc,h⟩ := roots _ hY
    exact ⟨_,mul_pos hc (restricted_strict hx hi),h x⟩
  have hm (Y) (hY : Y ∈ M) : ∃ z : ℂ, z.re < 0 ∧ ⁅S.A x,Y⁆ = z • Y := by
    obtain ⟨i,c,hi,hc,h⟩ := neg _ hY
    refine ⟨_,?_,h x⟩
    rw [Complex.neg_re,Complex.ofReal_re,neg_lt_zero]
    exact mul_pos hc (restricted_strict hx hi)
  have hs := real_positive_space (ad ℂ g (S.A x)) N M _ ht hn hm
    (fun Y hy ↦ (Submodule.mem_iInf _).mp hy x) σ (fun Y ↦ by
      change σ ⁅S.A x,Y⁆ = ⁅S.A x,σ Y⁆
      rw [hb,ha])
  have ha' : Submodule.span ℂ (Set.range S.A) ≤
      (Submodule.span ℂ (Set.range S.A)).comap σ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact Submodule.subset_span ⟨y,(ha y).symm⟩
  intro Y hy
  obtain ⟨B,hB,D,hD,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hs hB,_,ha' hD,rfl⟩

end Langlands.RealCoveringGroups.StandardIntegral
