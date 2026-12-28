import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedTests
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MinimalMonoform
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.OrdinaryHead

/-! # The simple quotient from a single minimal Bruhat expansion -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι ℝ X Y} [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {J : Set ι} [Fintype J] {ξ ρM : X} {x : Dual ℝ X} {m : ι → ℝ}
  (hξ : IsParabolicallyPositive P₀ b J (P₀.toLinearMap ξ))
  (hx : IsParabolicallyPositive P₀.flip b.flip J x)
  (hm : ∀ (v : P₀.weylGroup) i, m (P₀.weylGroupToPerm v i) = m i)

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p : Type*} [LieRing p] [LieAlgebra ℂ p]
  {A : Splitting e p} {a : l}


variable {u : Type*} [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {E : Type*} [AddCommGroup E] [Module ℂ E] {ω : ℂ}
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
  (M : Set l) (Z : Dual ℝ X → l)

set_option quotPrecheck false
local notation "I" => (Parabolic.induction A.r ν τ d P e.i A.j)
local notation "D₊" => (Parabolic.induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "V₊" => (joint (I).compact (I).differential)
local notation "N₊" => ((D₊).differential '' A.positiveDirections a)
local notation "N₀" => ((D₊).differential '' (e.b '' M))
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace A.r (A.t a) - ν a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hξ hx hm

set_option maxHeartbeats 3200000

/-- The negative canonical induction is monoform from a single Bruhat
expansion and the ordinary tempered criterion for the inducing dual.

Blueprint: unitary_shimura.tempered_monoform
-/
theorem tempered_monoform
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ v, d a v = ω • v)
    (hz : power (dualLie hτ '' M) 1 ≠ ⊤)
    (hc : ∀ i j, ⁅Z i,Z j⁆ = 0)
    (hM : ∀ Y ∈ M, ∃ (i : ι) (c : ℝ), 0 < c ∧ b.IsPos i ∧
      P₀.coroot i ∈ Submodule.span ℝ (P₀.coroot '' J) ∧
      ∀ y : Dual ℝ X, ⁅Z y,Y⁆ = ((c * y (P₀.root i) : ℝ) : ℂ) • Y)
    (ht : HasTemperedExponents P₀ J ρM (fun y ↦ dualLie hτ (Z y)) (dualLie hτ '' M))
    (he : HasBruhatExpansion P₀ b J m ξ ρM x (fun y ↦ dualLie hτ (Z y)) (dualLie hτ '' M)
      ((D₊).differential (e.b a)) (N₊ ∪ N₀) (LinearMap.ker (ε).toLinearMap))
    (hχ : (χ).re = x (restrictedHalfSum P₀ b m) - x ξ)
    (i : u →ₗ⁅ℂ⁆ g)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' M))
    (hg : IsFinitelyGeneratedLieAction ((D₊).differential.comp i)) :
    IsMonoform (D₊).obj.ρ := by
  have := dual_irreducible hτ had
  have hω' (f : (finitePart τ.dual).toSubmodule) : dualLie hτ a f = -ω • f := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    change -f.val (d a x) = -ω * f.val x
    rw [hω, map_smul, smul_eq_mul, neg_mul]
  have hr (Y) (hy : Y ∈ M) : ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y := by
    obtain ⟨j,c,hc',_,_,h⟩ := hM Y hy
    refine ⟨_,_,?_,h (P₀.coroot' j)⟩
    rw [P₀.root_coroot'_eq_pairing,P₀.pairing_same]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hc'.ne' two_ne_zero)
  have hf := A.finite_inducing_coinvariants (dualCharacter ν) (contragredient hτ)
    (fun k Y ↦ congrArg Neg.neg (hν k Y))
    (fun Y ↦ (congrArg Neg.neg (hν₀ Y)).trans neg_zero) M hr i hi hg
  refine minimal_monoform A (dualCharacter ν) (contragredient hτ)
    (fun k Y ↦ congrArg Neg.neg (hν k Y))
    (fun Y ↦ (congrArg Neg.neg (hν₀ Y)).trans neg_zero) hω' M hr hz i hi hg ?_
  rw [show dualCharacter ν a + halfTrace A.r (A.t a) + -ω = χ from by
    change -ν a + halfTrace A.r (A.t a) + -ω = χ
    abel]
  exact tempered_tests (A := A) (a := a) hξ hx hm
    (dualCharacter ν) (dual τ) (dualLie hτ) M Z hf hc hM ht he hχ

/-- No dualizing automorphism or Jacquet pairing is required to obtain
the greatest proper submodule and the multiplicity assertion.

Blueprint: unitary_shimura.tempered_monoform
-/
theorem tempered_head
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ v, d a v = ω • v)
    (hz : power (dualLie hτ '' M) 1 ≠ ⊤)
    (hc : ∀ i j, ⁅Z i,Z j⁆ = 0)
    (hM : ∀ Y ∈ M, ∃ (i : ι) (c : ℝ), 0 < c ∧ b.IsPos i ∧
      P₀.coroot i ∈ Submodule.span ℝ (P₀.coroot '' J) ∧
      ∀ y : Dual ℝ X, ⁅Z y,Y⁆ = ((c * y (P₀.root i) : ℝ) : ℂ) • Y)
    (ht : HasTemperedExponents P₀ J ρM (fun y ↦ dualLie hτ (Z y)) (dualLie hτ '' M))
    (he : HasBruhatExpansion P₀ b J m ξ ρM x (fun y ↦ dualLie hτ (Z y)) (dualLie hτ '' M)
      ((D₊).differential (e.b a)) (N₊ ∪ N₀) (LinearMap.ker (ε).toLinearMap))
    (hχ : (χ).re = x (restrictedHalfSum P₀ b m) - x ξ)
    (i : u →ₗ⁅ℂ⁆ g)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' M))
    (hg : IsFinitelyGeneratedLieAction ((D₊).differential.comp i))
    (hf' : IsFinitelyGeneratedLieAction (I).differential) :
    ∃ C : Subrepresentation V₊, IsGreatest {B | B ≠ ⊤} C ∧
      (GK.quotient (X := ofActions (I).compatible) C).obj.ρ.IsIrreducible ∧
      ∀ B : Subrepresentation V₊, B ≠ ⊤ → ∀ b :
        B.toRepresentation.IntertwiningMap
          (GK.quotient (X := ofActions (I).compatible) C).obj.ρ, b = 0 := by
    obtain ⟨c⟩ := A.dual_equiv ν hτ hν hν₀ had
    have h := tempered_monoform hξ hx hm ν hτ M Z hν hν₀ had hω hz hc hM ht he hχ i hi hg
    exact head_of_dual_monoform (I).compatible hf' (h.of_equiv c.symm)

end Langlands.RealCoveringGroups
