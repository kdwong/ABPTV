import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedRelative
import LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineMonoform
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingCharacter

/-! # Monoformness from the ordinary tempered criterion -/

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
  {H K p p' l g u E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} [HasCentralRadical ℂ g] [HasCentralRadical ℂ P.group.Lie]
  {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {τ : Representation ℂ H E}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ Q.group.Lie]
  {A : Splitting e p} {B : Splitting e p'} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

attribute [local instance] PairInduction.additive CompactInduction.additive

local notation "D" => (Dual ℝ X × Dual ℝ X)

universe w₀

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 3500000 in
/-- The negative induction is monoform and the ordinary forms factor under the minimal exponent
criterion and the structural hypotheses on the real pair.

Blueprint: unitary_shimura.cartan_leading
-/
theorem cartan_leading
    (hN : ∀ Y ∈ N, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N))
    (ho : Opposite A B a) {ψ : ℂ → LieCharacter ℂ l} (L : IsGradingLine e a ψ)
    (ν : LieCharacter ℂ l) (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
    (ha : Q.group.FiniteMultiplicities τ)
    {H' : g} {S' : Finset g} {S : Submodule ℂ g}
    (hI : Osborne.IsIwasawa P i S H' S') (hH : ∃ Y, A.j Y = H')
    (hg : ∀ μ : LieCharacter ℂ l, (∀ k X, μ (Q.adjoint k X) = μ X) →
      (∀ U, μ (Q.embedding U) = 0) → IsFinitelyGeneratedLieAction
        ((induction A.r μ τ d P e.i A.j).differential.comp i))
    {ω : ℂ} (hω : ∀ v, d a v = ω • v)
    (H₀ : D → l) {x : Dual ℝ X} (h₀ : H₀ (x,0) = a)
    (hb : ∀ X : g, ∃ y W Z, X = e.b (H₀ y) + i W + P.embedding Z)
    (hx : IsParabolicallyPositive R.flip b.flip J x)
    (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ))
    (hζ : IsParabolicallyPositive R b J (R.toLinearMap ζ))
    (hη : ∀ y, killingForm ℂ g (e.b a) (e.b (H₀ y)) = splitValue y ζ)
    {r : D → ℂ}
    (hd : ∀ y : Dual ℝ X, (ν (H₀ (y,0)) + halfTrace A.r (A.t (H₀ (y,0))) -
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
    IsMonoform (induction A.r ν τ d P e.i A.j).obj.ρ ∧
    IsLeadingQuotient ((induction A.r ν τ d P e.i A.j).differential (e.b a))
      ((induction A.r ν τ d P e.i A.j).differential '' (A.positiveDirections a ∪ e.b '' N))
      (ν a + halfTrace A.r (A.t a) + ω)
      (LinearMap.ker (compact_evaluation P e.i A.j A.r ν τ d).toLinearMap) := by
  obtain ⟨μ,hμ,hL,h₁,h₂⟩ := ho.exists_grading_line ν hν hν₀ L.compact L.stabilizer L.symmetric
  obtain ⟨σ,hσ⟩ := A.exists_compact_family μ (fun _ ↦ d) (fun _ ↦ hτ) h₁ h₂
  have hgen (z) : IsFinitelyGeneratedLieAction ((σ z).comp i) := by
    obtain ⟨φ,_⟩ := hσ.equiv A.sum z
    exact lie_generation_of_embedding (hg (μ z) (h₁ z) (h₂ z)) φ.toLinearMap φ.injective
      fun X v ↦ φ.toIntertwiningMap.isIntertwining _ _ (FreeMonoid.of (.inr (i X))) v
  obtain ⟨F,hF,hlt,U,hU,hrest⟩ := tempered_relative hσ hN hi ho hL hτ ha hgen hω H₀ h₀ hb
    hx hξ hζ hη (r := r) (by rw [hμ]; exact hd) ht hwalls hM hZ hr ht₀ hn₀ hj hK T α hT hα hx' hcoroot
  have := hF.to_subtype
  let p₁ (j : F) := j.val.1
  let p₂ (j : F) := j.val.2
  have hp (j : F) (t : ℝ) (ht : 0 ≤ t) :
      μ 0 a + halfTrace A.r (A.t a) + ω - t ≠ p₁ j := by
    intro he
    have hh := hlt j.val j.property
    have he' := congrArg Complex.re he
    change _ = j.val.1.re at he'
    rw [Complex.sub_re,Complex.ofReal_re] at he'
    linarith
  have hm := hσ.affine_leading hL.affine i hI hH N (fun X _ ↦ ho.central X) hi
    hτ (h₁ 0) (h₂ 0) hω hN hM p₁ p₂ hp hU (fun z hz a f hf hu he ↦ by
      obtain ⟨k,hk,he'⟩ := hrest z hz a f hf hu he
      exact ⟨⟨k,hk⟩,he'⟩) (fun z ↦ hg (μ z) (h₁ z) (h₂ z))
  rw [hμ] at hm
  exact hm

set_option maxHeartbeats 3500000 in
/-- The negative induction is monoform under the minimal exponent
criterion and the structural hypotheses on the real pair.

Blueprint: unitary_shimura.cartan_monoform
-/
theorem cartan_monoform
    (hN : ∀ Y ∈ N, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N))
    (ho : Opposite A B a) {ψ : ℂ → LieCharacter ℂ l} (L : IsGradingLine e a ψ)
    (ν : LieCharacter ℂ l) (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
    (ha : Q.group.FiniteMultiplicities τ)
    {H' : g} {S' : Finset g} {S : Submodule ℂ g}
    (hI : Osborne.IsIwasawa P i S H' S') (hH : ∃ Y, A.j Y = H')
    (hg : ∀ μ : LieCharacter ℂ l, (∀ k X, μ (Q.adjoint k X) = μ X) →
      (∀ U, μ (Q.embedding U) = 0) → IsFinitelyGeneratedLieAction
        ((induction A.r μ τ d P e.i A.j).differential.comp i))
    {ω : ℂ} (hω : ∀ v, d a v = ω • v)
    (H₀ : D → l) {x : Dual ℝ X} (h₀ : H₀ (x,0) = a)
    (hb : ∀ X : g, ∃ y W Z, X = e.b (H₀ y) + i W + P.embedding Z)
    (hx : IsParabolicallyPositive R.flip b.flip J x)
    (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ))
    (hζ : IsParabolicallyPositive R b J (R.toLinearMap ζ))
    (hη : ∀ y, killingForm ℂ g (e.b a) (e.b (H₀ y)) = splitValue y ζ)
    {r : D → ℂ}
    (hd : ∀ y : Dual ℝ X, (ν (H₀ (y,0)) + halfTrace A.r (A.t (H₀ (y,0))) -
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
    IsMonoform (induction A.r ν τ d P e.i A.j).obj.ρ :=
  (cartan_leading hN hi ho L ν hν hν₀ hτ ha hI hH hg hω H₀ h₀ hb hx hξ hζ hη hd ht
    hwalls hM hZ hr ht₀ hn₀ hj hK T α hT hα hx' hcoroot).1

end Langlands.RealCoveringGroups.StandardIntegral
