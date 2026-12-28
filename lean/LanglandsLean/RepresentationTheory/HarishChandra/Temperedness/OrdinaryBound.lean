import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.WeylOrdinary
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedDescent
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.FullEvaluation

/-! # The minimal ordinary exponent in a transverse deformation -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {b : R.Base} {J : Set ι} [Fintype J] {ζ ξ ρM : X}
  {H K p p' l g u E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} [HasCentralRadical ℂ g] [HasCentralRadical ℂ P.group.Lie]
  {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E} {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}
  {A : Splitting e p} {B : Splitting e p'} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

local notation "D" => (Dual ℝ X × Dual ℝ X)

universe w₀

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2350000 in
/-- At the least real part the actual exponent and its slope are
both fixed by the inducing parameter.

Blueprint: unitary_shimura.ordinary_bound
-/
theorem ordinary_bound
    (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
    (hN : ∀ Y ∈ N, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N))
    (ho : Opposite A B a) (L : IsGradingLine e a ν)
    (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
    (ha : Q.group.FiniteMultiplicities τ)
    (hg : ∀ z, IsFinitelyGeneratedLieAction ((σ z).comp i))
    {ω : ℂ} (hω : ∀ v, d a v = ω • v)
    (H₀ : D → l) {x : Dual ℝ X} (h₀ : H₀ (x,0) = a)
    (hn : ∀ y U, ∃ W, ⁅e.b (H₀ y),i U⁆ = i W)
    (hb : ∀ X : g, ∃ y W Z, X = e.b (H₀ y) + i W + P.embedding Z)
    (hx : IsParabolicallyPositive R.flip b.flip J x)
    (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ))
    (hζ : IsParabolicallyPositive R b J (R.toLinearMap ζ))
    (hη : ∀ y, killingForm ℂ g (e.b a) (e.b (H₀ y)) = splitValue y ζ)
    {r : D → ℂ}
    (hd : ∀ y : Dual ℝ X, (ν 0 (H₀ (y,0)) + halfTrace A.r (A.t (H₀ (y,0))) -
      r (y,0)).re = -y ξ - y ρM)
    (ht : HasTemperedExponents R J ρM (fun y ↦ d (H₀ (y,0))) (d '' N))
    (hwalls : ∀ j : b.support, Nonempty (MinimalWall.{w₀} P i (fun y ↦ e.b (H₀ y)) r
      (splitPull R (RootPairing.weylGroup.ofIdx R j))))
    (v : R.weylGroup) (c : D → ℂ)
    (hc : ¬{z : ℂ | IsOrdinaryWeight (σ z) i (fun y ↦ e.b (H₀ y))
      (fun y ↦ c y + z * splitValue y (v • ζ))}.Countable) :
    (ν 0 a + halfTrace A.r (A.t a) + ω).re < (c (x,0)).re ∨
      c (x,0) = ν 0 a + halfTrace A.r (A.t a) + ω ∧ v • ζ = ζ := by
  obtain ⟨S,hS,hV⟩ := h.countable hτ 0
  obtain ⟨w,hw,hi',C,hC,hc'⟩ := weyl_ordinary hζ hwalls h.compatible hS hV v hc
  obtain ⟨f,hf,hu,he⟩ := h.full_evaluation hN hi ho L hτ ha H₀ hn hb hg
    (fun y ↦ C y + r y) (by simpa only [hη] using hc')
  have hx' : C (x,0) + r (x,0) = ν 0 a + halfTrace A.r (A.t a) + ω := by
    have hex : ∃ v, f v ≠ 0 := by
      by_contra! hz
      exact hf (LinearMap.ext hz)
    obtain ⟨v,hv⟩ := hex
    have he' := he (x,0) v
    rw [h₀,hω,map_smul,smul_eq_mul,smul_eq_mul] at he'
    have hh := mul_right_cancel₀ hv he'
    rw [hh]
    ring
  by_cases h₁ : w = 1
  · refine Or.inr ⟨?_,by rw [← hw,h₁,one_smul]⟩
    have h := hC (x,0)
    rw [h₁,splitPull_one] at h
    rw [← hx',h,sub_add_cancel]
  have hs := ht.ordinary_descent hξ hx (d := fun y ↦ ν 0 (H₀ (y,0)) +
    halfTrace A.r (A.t (H₀ (y,0)))) (r := fun y ↦ r (y,0)) hd C hf hu
    (fun y ↦ he (y,0)) hi' h₁
  rw [hC,Complex.sub_re] at hs
  left
  rw [← hx',Complex.add_re]
  linarith

end Langlands.RealCoveringGroups.StandardIntegral
