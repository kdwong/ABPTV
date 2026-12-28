import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitOrbitReflection
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RecurringSlope
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RecurringReflection

/-! # Weyl orbit of a slope occurring on an uncountable parameter set -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem]
  {b : R.Base} {J : Set ι} {ζ : X}
  {H K p p' l g u E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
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
/-- Reflection of ordinary weights and Schur's lemma suffice for the slope orbit.

Blueprint: unitary_shimura.ordinary_slope_orbit
-/
theorem ordinary_slope_orbit
    (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
    (hN : ∀ Y ∈ N, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N))
    (ho : Opposite A B a) (L : IsGradingLine e a ν)
    (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
    (ha : Q.group.FiniteMultiplicities τ)
    (hg : ∀ z, IsFinitelyGeneratedLieAction ((σ z).comp i))
    (hζ : IsParabolicallyPositive R b J (R.toLinearMap ζ))
    {r : D → ℂ}
    (hM : power (d '' N) 1 ≠ ⊤)
    {s : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
    {j : s →ₗ⁅ℂ⁆ g} {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]
    {Δ : t} {Z : D → t}
    (hr : IsCartanRefinement j t Δ i Z)
    (ht₀ : ∀ X : t, ∃ Y, A.j Y = j X)
    (hn₀ : ∀ X : positiveRootSubalgebra t Δ, ∃ Y, A.j Y = j X)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
    (hK : ∀ k, ∃ a : s →ₗ⁅ℂ⁆ s, (∀ X, P.adjoint k (j X) = j (a X)) ∧
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s),
        UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp a) z.val = z.val)
    (hwalls : ∀ k : b.support, Nonempty (MinimalWall.{w₀} P i (fun y ↦ j (Z y)) r
      (splitPull R (RootPairing.weylGroup.ofIdx R k))))
    (hη : ∀ y, killingForm ℂ g (e.b a) (j (Z y)) = splitValue y ζ)
    (hp : ∃ B : (IsKilling.rootSystem t).Base,
      IsCorootProjection b B Z {X | ∃ Y, j X = P.embedding Y})
    {c f : D → ℂ} (hc : ¬{z : ℂ | IsOrdinaryWeight (σ z) i (fun y ↦ j (Z y))
      (fun y ↦ c y + z * f y)}.Countable) :
    ∃ v : R.weylGroup, ∀ y, f y = splitValue y (v • ζ) := by
  obtain ⟨B₀,hB⟩ := hp
  let μ := (killingForm ℂ g (e.b a)).comp (j.comp t.incl).toLinearMap
  let F := fun b : D → ℂ ↦ ∃ c : D → ℂ,
    ¬{z : ℂ | IsOrdinaryWeight (σ z) i (fun y ↦ j (Z y)) (fun y ↦ c y + z * b y)}.Countable
  have hμ (X : t) (hx : ∃ Y, j X = P.embedding Y) : μ X = 0 := by
    obtain ⟨Y,hY⟩ := hx
    change killingForm ℂ g (e.b a) (j X) = 0
    rw [hY,L.compact]
  refine split_orbit_of_reflection hB μ hμ hζ hη F ?_ ?_ f ⟨c,hc⟩
  · intro k b hb
    obtain ⟨M⟩ := hwalls k
    obtain ⟨S,hS,hV⟩ := h.countable hτ 0
    exact M.reflect_slope h.compatible hS hV hb
  · rintro b ⟨d',hd'⟩
    obtain ⟨w,hk,he⟩ := h.recurring_slope hN hi hr ht₀ hn₀ L ho hτ ha hM hg hj hK hd'
    refine ⟨w,?_,he⟩
    rintro X ⟨Y,hY⟩
    exact hk X Y hY

end Langlands.RealCoveringGroups.StandardIntegral
