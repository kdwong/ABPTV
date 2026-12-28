import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.OrdinarySlopeOrbit
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.OrdinaryBound

/-! # Generic relative exponents of a tempered induction -/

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

set_option maxHeartbeats 3100000 in
/-- The minimal tempered criterion replaces a spectral bound on
the kernel of evaluation.

Blueprint: unitary_shimura.tempered_relative
-/
theorem tempered_relative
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
    (hM : power (d '' N) 1 ≠ ⊤)
    {s : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
    {j : s →ₗ⁅ℂ⁆ g} {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]
    {Δ : t} {Z : D → t}
    (hZ : ∀ y, j (Z y) = e.b (H₀ y))
    (hr : IsCartanRefinement j t Δ i Z)
    (ht₀ : ∀ X : t, ∃ Y, A.j Y = j X)
    (hn₀ : ∀ X : positiveRootSubalgebra t Δ, ∃ Y, A.j Y = j X)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
    (hK : ∀ k, ∃ a : s →ₗ⁅ℂ⁆ s, (∀ X, P.adjoint k (j X) = j (a X)) ∧
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s),
        UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp a) z.val = z.val)
    {Λ : Type*} [Countable Λ] (T : Λ → g) (α : Λ → D → ℂ)
    (hT : Submodule.span ℂ (Set.range i) = Submodule.span ℂ (Set.range T))
    (hα : ∀ k y, ⁅e.b (H₀ y),T k⁆ = α k y • T k)
    (hx' : ∀ k, ∃ t : ℝ, 0 ≤ t ∧ α k (x,0) = t)
    (hcoroot : ∃ Δ₀ : (IsKilling.rootSystem t).Base,
      IsCorootProjection b Δ₀ Z {X | ∃ Y, j X = P.embedding Y}) :
    ∃ S : Set (ℂ × ℂ), S.Countable ∧
      (∀ k ∈ S, (ν 0 a + halfTrace A.r (A.t a) + ω).re < k.1.re) ∧
      ∃ U : Set ℂ, ¬U.Countable ∧ ∀ z ∈ U, ∀ (μ : ℂ) (f : Module.Dual ℂ V),
      (∃ v, q v = 0 ∧ f v ≠ 0) → (∀ X v, q v = 0 → f (σ z (i X) v) = 0) →
      (∀ v, q v = 0 → f (σ z (e.b a) v) = μ • f v) → ∃ k ∈ S, μ = k.1 + z * k.2 := by
  have hn (y U) : ∃ W, ⁅e.b (H₀ y),i U⁆ = i W := by
    rw [← hZ]
    exact hr.stable (Z y) U
  have he : j (Z (x,0)) = e.b a := by rw [hZ,h₀]
  refine h.induced_relative hN hi hr ht₀ hn₀ L ho hτ ha hM hg hj hK hω (x,0) he
    (by simpa only [hZ] using hb) T α hT (by simpa only [hZ] using hα) hx' ?_
  intro w c β _ hc
  obtain ⟨v,hv⟩ := ordinary_slope_orbit h hN hi ho L hτ ha hg hζ (r := r) hM
    hr ht₀ hn₀ hj hK (by simpa only [hZ] using hwalls) (by simpa only [hZ] using hη)
    hcoroot hc
  change ∀ y, β (Z y) = splitValue y (v • ζ) at hv
  have hc' : ¬{z : ℂ | IsOrdinaryWeight (σ z) i (fun y ↦ e.b (H₀ y))
      (fun y ↦ c y + z * splitValue y (v • ζ))}.Countable := by
    simpa only [hZ,hv] using hc
  have hbnd := ordinary_bound h hN hi ho L hτ ha hg hω H₀ h₀ hn hb hx hξ hζ hη
    hd ht hwalls v c hc'
  refine hbnd.imp_right fun hu ↦ ⟨hu.1,fun y ↦ ?_⟩
  exact (hv y).trans (by rw [hu.2,hZ,hη])

end Langlands.RealCoveringGroups.StandardIntegral
