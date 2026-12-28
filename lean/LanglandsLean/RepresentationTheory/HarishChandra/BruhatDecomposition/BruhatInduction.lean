import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.BruhatWeights
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetInduction

/-! # Algebraic induction with Bruhat weights and the restricted Casselman pairing -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι ℝ X Y} [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {J : Set ι} [Fintype J] {ξ : X} {x : X →ₗ[ℝ] ℝ}
  (hξ : IsParabolicallyPositive P₀ b J (P₀.toLinearMap ξ))
  (hx : ∀ i, b.IsPos i → 0 ≤ x (P₀.root i))
  (hx' : ∀ i ∈ b.support, i ∉ J → 0 < x (P₀.root i))

variable {H K p q l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e q) (B : Splitting e p)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
  {a : l} {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (Parabolic.induction A.r ν τ d P e.i A.j)
local notation "O" => (Parabolic.induction B.r ν τ d P e.i B.j)
local notation "D₊" => (Parabolic.induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "X₊" => (joint (I).compact (I).differential)
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace A.r (A.t a) - ν a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


local notation "V₀" => (D₊).obj
local notation "C₀" => (A.coinvariants (D₊).compatible)
local notation "N₊" => ((D₊).differential '' A.positiveDirections a)
local notation "A₀" => ((D₊).differential (e.b a))

include hξ hx hx'

set_option maxHeartbeats 2200000 in
/-- An algebraic image theorem with ordinary Levi restriction,
a minimal Bruhat filtration, and the Casselman pairing as inputs.

Blueprint: unitary_shimura.bruhat_induction
-/
theorem bruhat_induction (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hval : x ξ = (ν a).re)
    (hC : IsHarishChandraModule Q (C₀).compact (C₀).differential)
    (M : Set l)
    (hsep : ∀ v, (∀ k, v ∈ power N₊ 1 ⊔ power ((D₊).differential '' (e.b '' M)) k) →
      v ∈ power N₊ 1)
    (F : ℕ → Submodule ℂ (Dual ℂ V₀)) (s : ℕ)
    (hF : torsion (N₊ ∪ (D₊).differential '' (e.b '' M)) ≤ F s)
    (h0 : ∀ f ∈ F 0, ∀ v, ε v = 0 → f v = 0)
    (hstep : ∀ i < s, F (i+1) ≤ F i ⊔ Submodule.span ℂ {f |
      ∃ (w : P₀.weylGroup) (c : J → ℝ) (d : ℝ) (μ : ℂ) (m : ℕ),
        (∀ j ∈ inversions P₀ b w, P₀.coroot j ∉ Submodule.span ℝ (P₀.coroot '' J)) ∧
        (∀ j, 0 ≤ c j) ∧ 0 ≤ d ∧ (w ≠ 1 ∨ 0 < d) ∧
        μ.re = -(halfTrace A.r (A.t a)).re + ω.re + x (w • ξ) -
          (∑ j : J, c j * x (P₀.root (P₀.weylGroupToPerm w j))) - d ∧
        ((-(A₀).dualMap - μ • (1 : End ℂ (Dual ℂ V₀))) ^ m) f ∈ F i})
    (hp : HasLeadingPairing (I).compatible e.i (A.positiveDirections a) (e.b a) χ) :
    ∃ T : IntertwiningMap X₊ (O).obj.ρ,
      IsHarishChandraModule P (I).compact (I).differential ∧
      harishChandra P (GK.submodule (X := O) (T.range _ _)) ∧
      IsGreatest {S : Subrepresentation X₊ | S ≠ ⊤} (T.ker _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ C : Subrepresentation X₊, C ≠ ⊤ →
        ∀ b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation, b = 0) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ q : IntertwiningMap X₊ π, Function.Surjective q →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (q v)).val = T v := by

  refine jacquet_induction A B ν hτ ho hν hν₀ had hω ?_ hp
  refine ho.excludesRay (D₊).compatible M hC hsep ?_ F s hF h0 ?_
  · intro v hv
    change ε v = 0 at hv
    change ε ((D₊).differential (e.b a) v) = 0
    rw [← A.jt a, compact_evaluation_lie, hv, map_zero]
  · apply bruhat_weights hξ hx hx'
    intro i hi
    refine (hstep i hi).trans (sup_le le_sup_left ?_)
    refine le_sup_of_le_right (Submodule.span_mono ?_)
    rintro f ⟨w,c,y,μ,m,hw,hc,hy,hn,he,hf⟩
    refine ⟨w,c,y,μ,m,hw,hc,hy,hn,?_,hf⟩
    rw [he, hval, Complex.sub_re, Complex.sub_re]
    ring

end Langlands.RealCoveringGroups
