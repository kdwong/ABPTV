import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.InducedWeights

/-! # Each recurring slope is the restriction of a Weyl translate -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (P : HarishChandraPair K g)
  (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable {P σ} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)


open Jacquet

variable {J : Set l} (hJ : ∀ Y ∈ J, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
  {a : l} {u : Type*} [LieRing u] [LieAlgebra ℂ u] {i : u →ₗ⁅ℂ⁆ g}
  (hi : Submodule.span ℂ (Set.range i) =
    Submodule.span ℂ (A.positiveDirections a ∪ e.b '' J))

variable {s I : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  {j : s →ₗ⁅ℂ⁆ g} {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]
  {Δ : t} {Z : I → t}
  (hr : IsCartanRefinement j t Δ i Z)
  (ht : ∀ X : t, ∃ Y, A.j Y = j X)
  (hn : ∀ X : positiveRootSubalgebra t Δ, ∃ Y, A.j Y = j X)
  {p' : Type*} [LieRing p'] [LieAlgebra ℂ p'] {B : Splitting e p'}
  [HasCentralRadical ℂ g] (L : IsGradingLine e a ν) (ho : Opposite A B a)
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
  (hM : power (d '' J) 1 ≠ ⊤)
  (hg : ∀ z, IsFinitelyGeneratedLieAction ((σ z).comp i))
  (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
  (hK : ∀ k, ∃ a : s →ₗ⁅ℂ⁆ s, (∀ X, P.adjoint k (j X) = j (a X)) ∧
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s),
        UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp a) z.val = z.val)

set_option quotPrecheck false
local notation "R₀" => IsKilling.rootSystem t
local notation "ζ₀" => ((killingForm ℂ g (e.b a)).comp (j.comp t.incl).toLinearMap)

include h hJ hi hr ht hn L ho hτ ha hM hg hj hK

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2450000 in
/-- Start with the prescribed affine weight before selecting a finite list.

Blueprint: harish_chandra.recurring_slope
-/
theorem IsCompactFamily.recurring_slope {c b : I → ℂ}
    (hc : ¬{z : ℂ | IsOrdinaryWeight (σ z) i (fun y ↦ j (Z y))
      (fun y ↦ c y + z * b y)}.Countable) :
    ∃ w : (R₀).weylGroup, let β := w • ζ₀
      (∀ (X : t) (Y : P.group.Lie), j X = P.embedding Y → β X = 0) ∧
      ∀ y, b y = β (Z y) := by
  obtain ⟨r,D,hd,hD,_,hw⟩ := h.induced_weights_on hJ hi hr ht hn L ho hτ ha hM hg hj hK hc
  let β := fun w : (R₀).weylGroup ↦ w • ζ₀
  let F := fun (z : ℂ) (w : (R₀).weylGroup) ↦
    (∀ y, c y + z * b y = r w y + z * β w (Z y)) ∧
    ∀ (X : t) (Y : P.group.Lie), j X = P.embedding Y → β w X = 0
  have : Finite (R₀).weylGroup := RootPairing.finite_weylGroup R₀
  have h₁ (z) (hz : z ∈ D) : ∃ w, F z w := by
    obtain ⟨w,he,hk,_⟩ := hw z hz _ (hd hz)
    exact ⟨w,he,hk⟩
  obtain ⟨w,hw'⟩ := uncountable_choice hD F h₁
  have hi' : {z ∈ D | F z w}.Infinite := fun h ↦ hw' h.countable
  obtain ⟨z,hz⟩ := hi'.nonempty
  exact ⟨w,hz.2.2,fun y ↦ (affine_identity hw' (fun _ hx ↦ hx.2.1 y)).2⟩

end Langlands.HarishChandra.Parabolic
