import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanMonoform
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.AlgebraicGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.MonoformHead
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComparisonInduction

/-! # The simple quotient of a general standard induction -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe κ γ v

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {b : R.Base} {J : Set ι} [Fintype J] {ζ ξ ρM : X}
  {K : Type κ} {g : Type γ} {E : Type v} {H p p' l u u₂ : Type*}
  [LieRing u₂] [LieAlgebra ℂ u₂] [Group H] [Group K]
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

variable {ι₀ : Type*} [Fintype ι₀] {X₀ : ι₀ → g} {z : ι₀ → P.group.Lie}
  {d₀ a₀ : ι₀ → ι₀ → ι₀ → ℝ} {k₀ : ι₀}

variable (ν : LieCharacter ℂ l) (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "D₊" => (induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "V₊" => (joint (I).compact (I).differential)
local notation "D" => (Dual ℝ X × Dual ℝ X)

universe w₀

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 5200000 in
/-- The simple head and its multiplicity for tempered standard modules.
All conditions on exponents concern the inducing representation.

Blueprint: unitary_shimura.tempered_head
-/
theorem tempered_head
    (hN : ∀ Y ∈ N, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N))
    (ho : Opposite A B a) {ψ : ℂ → LieCharacter ℂ l} (L : IsGradingLine e a ψ)
    (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (ha : Q.group.FiniteMultiplicities τ)
    {H' : g} {S' : Finset g} {S : Submodule ℂ g}
    (hI : Osborne.IsIwasawa P i S H' S') (hH : ∃ Y, A.j Y = H')
    (i₁ : u₂ →ₗ⁅ℂ⁆ l) (hi₁ : Submodule.span ℂ (Set.range i₁) = Submodule.span ℂ N)
    {H₁ : l} {S₁ : Finset l} {S₂ : Submodule ℂ l}
    (hJ : Osborne.IsIwasawa Q i₁ S₂ H₁ S₁)
    (hn₁ : ∀ Y ∈ S₂, Y ∈ i₁.range.normalizer)
    (hz : Casimir.IsCompactForm.{max κ γ v,_,_,_} P z)
    (hadapt : Casimir.IsAdapted P z X₀ d₀ a₀ k₀)
    (hX : ∀ k, ∃ Y, A.j Y = X₀ k - P.embedding (z k) ∧ A.r Y ∈ i₁.range.normalizer)
    (hspan : Casimir.HasIntegralSpan P z)
    (H₀ : D → l) {x : Dual ℝ X} (h₀ : H₀ (x,0) = a)
    (hb : ∀ X : g, ∃ y W Z, X = e.b (H₀ y) + i W + P.embedding Z)
    (hx : IsParabolicallyPositive R.flip b.flip J x)
    (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ))
    (hζ : IsParabolicallyPositive R b J (R.toLinearMap ζ))
    (hη : ∀ y, killingForm ℂ g (e.b a) (e.b (H₀ y)) = splitValue y ζ)
    {r : D → ℂ}
    (hd : ∀ y : Dual ℝ X, (-ν (H₀ (y,0)) + halfTrace A.r (A.t (H₀ (y,0))) -
      r (y,0)).re = -y ξ - y ρM)
    (ht : HasTemperedExponents R J ρM (fun y ↦ dualLie hτ (H₀ (y,0)))
      (dualLie hτ '' N))
    (hwalls : ∀ j : b.support, Nonempty (MinimalWall.{w₀} P i (fun y ↦ e.b (H₀ y)) r
      (splitPull R (RootPairing.weylGroup.ofIdx R j))))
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
    IsHarishChandraModule P (I).compact (I).differential ∧
    IsHarishChandraModule P (D₊).compact (D₊).differential ∧
    IsMonoform (D₊).obj.ρ ∧
    ∃ C : Subrepresentation V₊, IsGreatest {B | B ≠ ⊤} C ∧
      (GK.quotient (X := ofActions (I).compatible) C).obj.ρ.IsIrreducible ∧
      ∀ B : Subrepresentation V₊, B ≠ ⊤ → ∀ b :
        B.toRepresentation.IntertwiningMap
          (GK.quotient (X := ofActions (I).compatible) C).obj.ρ, b = 0 := by
  have := P.finite
  obtain ⟨hD,hV⟩ := A.algebraic_generation ν hτ hν hν₀ ha hJ hn₁ hz hadapt hX hspan
  have := dual_irreducible hτ ha
  have := dual_nontrivial hτ
  have hA := dual_admissible Q.reductive hτ.1 ha
  have hnz : power (dualLie hτ '' N) 1 ≠ ⊤ := by
    have hmap := congrArg (Submodule.map (dualLie hτ).toLinearMap) hi₁
    rw [Submodule.map_span,Submodule.map_span,← Set.range_comp] at hmap
    have hpow : power (Set.range ((dualLie hτ).comp i₁)) = power (dualLie hτ '' N) :=
      power_eq_of_span hmap
    rw [← hpow]
    obtain ⟨_,hs⟩ := hJ.first_separation hn₁ (contragredient hτ) hA
    intro heq
    obtain ⟨y,hy⟩ := exists_ne (0 : (finitePart τ.dual).toSubmodule)
    exact hy (hs y fun k ↦ heq.symm ▸ Submodule.mem_top)
  obtain ⟨ω,hω⟩ := central_scalar (contragredient hτ) hA ho.fixed ho.central
  have hg (μ : LieCharacter ℂ l) (h₁ : ∀ k X, μ (Q.adjoint k X) = μ X)
      (h₂ : ∀ U, μ (Q.embedding U) = 0) :=
    (hI.good (A.harish_chandra_induction μ (contragredient hτ)
      h₁ h₂ hA hJ hn₁ hz hadapt hX hspan)).finite
  have hm := cartan_monoform hN hi ho L (dualCharacter ν)
    (fun k X ↦ congrArg Neg.neg (hν k X)) (fun U ↦ (congrArg Neg.neg (hν₀ U)).trans neg_zero)
    (contragredient hτ) hA hI hH hg hω H₀ h₀ hb hx hξ hζ hη hd ht hwalls hnz
    hZ hr ht₀ hn₀ hj hK T α hT hα hx' hcoroot
  obtain ⟨φ⟩ := A.dual_equiv ν hτ hν hν₀ ha
  exact ⟨hV,hD,hm,head_of_dual_monoform (I).compatible hV.2.2 (hm.of_equiv φ.symm)⟩

end Langlands.RealCoveringGroups.StandardIntegral
