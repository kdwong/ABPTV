import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedInduction
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ParabolicPairing
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.BidualEstimate

/-! # Intertwining operators under the ordinary Levi tempered criterion -/

noncomputable section

open scoped Classical
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {H K l g E : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d).IsIrreducible]
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] [Module.Finite ℂ Ω]
  {ν : Ω → LieCharacter ℂ l} {a : l} {o w : Ω}

variable {ι₀ X Y : Type*} [Fintype ι₀]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι₀ ℝ X Y} [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ ρM : X} {x : Module.Dual ℝ X} {m : ι₀ → ℝ}
variable
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (s t : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))
  (hτ : IsGKModule Q τ d) {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (Parabolic.induction (A s).r (ν o) τ d P e.i (A s).j)
local notation "D₊" => (Parabolic.induction (A s).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A s).j)
local notation "ε" => (compact_evaluation P e.i (A s).j (A s).r (dualCharacter (ν o)) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace (A s).r ((A s).t a) - (ν o) a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "D₋" => (Parabolic.induction (A t).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A t).j)
local notation "O" => (Parabolic.induction (A t).r (ν o) τ d P e.i (A t).j)
local notation "ε₀" => (compact_evaluation P e.i (A t).j (A t).r (ν o) τ d)
local notation "C₁" => ((A s).coinvariants (D₊).compatible)
local notation "C₂" => ((A t).coinvariants (O).compatible)
local notation "N₁" => ((D₊).differential '' (A s).positiveDirections a)
local notation "N₂" => ((O).differential '' (A t).positiveDirections (-a))
local notation "χ₂" => (halfTrace (A t).r ((A t).t (-a)) - dualCharacter (ν o) (-a) - ω)


local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

set_option maxHeartbeats 8800000 in
/-- The assumptions at the two ends concern the two ordinary
Levi restrictions, generation of the minimal Bruhat quotients,
and pairing of Jacquet modules. The exponent inequalities
are imposed only on the inducing representations.

Blueprint: unitary_shimura.tempered_standard_modules
-/
theorem tempered_standard_modules [Module.Finite ℂ g]
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ z h Z, ν z (Q.adjoint h Z) = ν z Z) (hν₀ : ∀ z U, ν z (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hω₀ : ω.re = 0) (hνx : (ν o a).re = x ξ)
    (hρ : (halfTrace (A s).r ((A s).t a)).re = x (restrictedHalfSum P₀ b m))
    (hx : IsParabolicallyPositive P₀.flip b.flip R x)
    (hm : ∀ (v : P₀.weylGroup) i, m (P₀.weylGroupToPerm v i) = m i)
    (M₁ : Set l) (Z₁ : Module.Dual ℝ X → l)
    (hC₁ : IsHarishChandraModule Q (C₁).compact (C₁).differential)
    (hsep₁ : ∀ v, (∀ k, v ∈ power N₁ 1 ⊔
      power ((D₊).differential '' (e.b '' M₁)) k) → v ∈ power N₁ 1)
    (hf₁ : Module.Finite ℂ ((finitePart τ.dual).toSubmodule ⧸ power (dualLie hτ '' M₁) 1))
    (hc₁ : ∀ i j, ⁅Z₁ i,Z₁ j⁆ = 0)
    (hM₁ : ∀ Y ∈ M₁, ∃ (i : ι₀) (c : ℝ), 0 < c ∧ b.IsPos i ∧
      P₀.coroot i ∈ Submodule.span ℝ (P₀.coroot '' R) ∧
      ∀ y : Module.Dual ℝ X, ⁅Z₁ y,Y⁆ = ((c * y (P₀.root i) : ℝ) : ℂ) • Y)
    (ht₁ : HasTemperedExponents P₀ R ρM (fun y ↦ dualLie hτ (Z₁ y)) (dualLie hτ '' M₁))
    (he₁ : HasBruhatExpansion P₀ b R m ξ ρM x (fun y ↦ dualLie hτ (Z₁ y)) (dualLie hτ '' M₁)
      ((D₊).differential (e.b a)) (N₁ ∪ (D₊).differential '' (e.b '' M₁))
      (LinearMap.ker (ε).toLinearMap))
    (M₂ : Set l) (Z₂ : Module.Dual ℝ X → l)
    (hC₂ : IsHarishChandraModule Q (C₂).compact (C₂).differential)
    (hsep₂ : ∀ v, (∀ k, v ∈ power N₂ 1 ⊔
      power ((O).differential '' (e.b '' M₂)) k) → v ∈ power N₂ 1)
    (hf₂ : Module.Finite ℂ (E ⧸ power (d '' M₂) 1))
    (hc₂ : ∀ i j, ⁅Z₂ i,Z₂ j⁆ = 0)
    (hM₂ : ∀ Y ∈ M₂, ∃ (i : ι₀) (c : ℝ), 0 < c ∧ b.IsPos i ∧
      P₀.coroot i ∈ Submodule.span ℝ (P₀.coroot '' R) ∧
      ∀ y : Module.Dual ℝ X, ⁅Z₂ y,Y⁆ = ((c * y (P₀.root i) : ℝ) : ℂ) • Y)
    (ht₂ : HasTemperedExponents P₀ R ρM (fun y ↦ d (Z₂ y)) (d '' M₂))
    (he₂ : HasBruhatExpansion P₀ b R m ξ ρM x (fun y ↦ d (Z₂ y)) (d '' M₂)
      ((O).differential (e.b (-a))) (N₂ ∪ (O).differential '' (e.b '' M₂))
      (LinearMap.ker (ε₀).toLinearMap))
    (hp₁ : ∀ C : Subrepresentation (joint (I).compact (I).differential),
      let X := GK.submodule (X := ofActions (I).compatible) C
      let D := contragredient X.compatible
      let U := (A t).coinvariants X.compatible
      let W := (A s).coinvariants D
      IsHarishChandraModule Q U.compact U.differential ∧
      IsHarishChandraModule Q W.compact W.differential ∧
      GradedPairing (positive_stable X.differential ((A t).positive_eigen (-a)))
        (positive_stable (dualLie X.compatible) ((A s).positive_eigen a)))
    (hp₂ : ∀ C : Subrepresentation (joint (D₋).compact (D₋).differential),
      let X := GK.submodule (X := ofActions (D₋).compatible) C
      let D := contragredient X.compatible
      let U := (A s).coinvariants X.compatible
      let W := (A t).coinvariants D
      IsHarishChandraModule Q U.compact U.differential ∧
      IsHarishChandraModule Q W.compact W.differential ∧
      GradedPairing (positive_stable X.differential ((A s).positive_eigen (- -a)))
        (positive_stable (dualLie X.compatible) ((A t).positive_eigen (-a))))
    (hg : IsFinitelyGeneratedLieAction (I).differential)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (j : leviSpace P₀ R → Ω)
    (hw : j ⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ = w)
    (α : ↥(relativeWalls P₀ R ξ) → Module.Dual ℂ Ω)
    (he : ∀ t y, α t (j y) = ((t.val y : ℝ) : ℂ))
    (hl : IsGradingLine e a (fun t : ℂ ↦ ν (t • w)))
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hst : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallInduction (A i) (A k) ν τ d (α r) o)) :
    ∃ (σ : RelativeChamber P₀ R ξ → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V₀)
      (h : ∀ i, IsCompactFamily (ρ := ρ₀) (i := e.i) P (A i).j (A i).r
        ν (fun _ ↦ d) (σ i) ev₀) (D : ∀ i k, Hom ρ₀ (σ i o) ρ₀ (σ k o)),
      IsStandardSystem ρ₀ σ (fun i ↦ i.val) w o D ∧
      (∀ (n : ℕ) (u : ℕ → {g : P₀.weylGroup // ∀ i ∈ R, P₀.weylGroupToPerm g i ∈ b.support})
          (v : ℕ → P₀.weylGroup),
        (u 0).val = 1 → (∀ i < n, (u (i+1)).val = v i * (u i).val) →
        (inversions P₀ b (u n).val).ncard = ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
        let F := fun i ↦ weylChambers hξ (u i)
        D (F 0) (F n) = string D F n) ∧
      let T := D s t
      IsGreatest {S : Subrepresentation (joint ρ₀ (σ s o)) | S ≠ ⊤} (T.ker _ _) ∧
      IsLeast {S : Subrepresentation (joint ρ₀ (σ t o)) | S ≠ ⊥} (T.range _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ U : Hom ρ₀ (σ s o) ρ₀ (σ t o), ∃! z : ℂ, U = z • T) ∧
      IsHarishChandraModule P ρ₀ (σ s o) ∧
      harishChandra P (GK.submodule (X := ofActions ((h t).compatible o)) (T.range _ _)) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ f : IntertwiningMap (joint ρ₀ (σ s o)) π, Function.Surjective f →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T v := by
  have hχ : (χ).re = x (restrictedHalfSum P₀ b m) - x ξ := by
    rw [Complex.sub_re, Complex.sub_re, hω₀, sub_zero, hνx, hρ]
  have hχ₂ : (χ₂).re = x (restrictedHalfSum P₀ b m) - x ξ := by
    rw [← hχ, map_neg, map_neg, map_neg, ho.trace_eq]
    rw [show -(dualCharacter (ν o) a) = ν o a from neg_neg _]
  have hb := tempered_induction hξ hx hm (dualCharacter (ν o)) (dual τ) (dualLie hτ)
    M₁ Z₁ ho hC₁ hsep₁ hf₁ hc₁ hM₁ ht₁ he₁ hχ
  have hb' := tempered_induction hξ hx hm (ν o) τ d M₂ Z₂ ho.symm hC₂ hsep₂ hf₂
    hc₂ hM₂ ht₂ he₂ hχ₂
  have hb₂ := (A t).bidual_estimate (ν o) hτ had (hν o) (hν₀ o) hb'
  exact standard_modules s t A hτ ho hν hν₀ had hω hb
    (ho.ordinary_comparison (I).compatible hp₁) hb₂
    (ho.symm.ordinary_comparison (D₋).compatible hp₂)
    hg hξ hs ht j hw α he hl haff hop hst

end Langlands.RealCoveringGroups.StandardIntegral
