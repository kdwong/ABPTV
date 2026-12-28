import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedCoroot
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.AdjointExtremal

/-! # The determinant weight for restricted root multiplicities -/

noncomputable section

open scoped Classical
open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

universe v

variable {ι U W : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  (R : RootPairing ι ℝ U W) [R.IsCrystallographic] [R.IsReduced] (Δ : R.Base)
  {K J : Type*} [Group K] {g : Type v} [LieRing g] [LieAlgebra ℂ g]
  {n : ℕ} {N : Set g} {H : Δ.support → g} {a : g} {X : J → g}

set_option maxHeartbeats 1200000 in
/-- Twice the restricted multiplicity gives the strict determinant weight.

Blueprint: unitary_shimura.restricted_extremal
-/
theorem restricted_extremal (P : HarishChandraPair K g)
    (p : g →ₗ[ℂ] Fin n → ℂ) (f : Fin n → g)
    (hp : ∀ i j, p (f i) j = if i = j then 1 else 0)
    {b : Fin n → ℂ} (hf : ∀ i, ⁅a,f i⁆ = b i • f i)
    (ha : ∀ y, p y = 0 → p ⁅a,y⁆ = 0)
    (hN : ∀ U ∈ N, (∃ t : ℂ, t ≠ 0 ∧ ⁅a,U⁆ = t • U) ∧
      ∀ y, p y = 0 → p ⁅U,y⁆ = 0)
    (hH : ∀ i y, p y = 0 → p ⁅H i,y⁆ = 0)
    (hX : ∀ j i, ⁅X j,f i⁆ ∈ Submodule.span ℂ (Set.range f))
    (m : ι → ℝ) (hm : ∀ (w : R.weylGroup) i, m (R.weylGroupToPerm w i) = m i)
    (hm' : ∀ i ∈ Δ.support, 0 < m i) (α : Fin n → ι) (c : Fin n → ℝ)
    (hc : ∀ k, (∑ j, if α j = k then c j else 0) = if Δ.IsPos k then m k else 0)
    (he : ∀ (k : Δ.support) j, ⁅H k,f j⁆ =
      ((c j * R.coroot' k.val (R.root (α j)) : ℝ) : ℂ) • f j) :
    Nonempty (ExtremalPair.{v} P N H a X) := by
  refine adjoint_extremal P p f hp hf ha hN hH hX fun k ↦ ?_
  have ht := restricted_trace R Δ m hm k.val k.property α c hc
  simp only [he,map_smul,Pi.smul_apply,hp,if_true,smul_eq_mul,mul_one,Complex.re_sum,
    Complex.ofReal_re,ht]
  exact mul_pos two_pos (hm' k.val k.property)

end Langlands.RealCoveringGroups.StandardIntegral
