import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.OrdinaryGalleries
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ComplexWalls
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylChambers
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberIntervals

/-! # Long operators and Weyl factorizations for general standard modules -/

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
  {b : P₀.Base} {R : Set ι₀} {ξ : X}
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
local notation "D₂" =>
  (Parabolic.induction (A t).r (dualCharacter (dualCharacter (ν o))) (dual (dual τ))
    (dualLie (contragredient hτ)) P e.i (A t).j)
local notation "ε₂" =>
  (compact_evaluation P e.i (A t).j (A t).r (dualCharacter (dualCharacter (ν o)))
    (dual (dual τ)) (dualLie (contragredient hτ)))
local notation "χ₂" => (halfTrace (A t).r ((A t).t (-a)) - dualCharacter (ν o) (-a) - ω)


local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

set_option maxHeartbeats 6300000 in
/-- The ordinary exponent criterion at the ends and parabolic
induction through wall Levi subgroups imply both the long image
and the reduced product formula in the full space of parameters.

Blueprint: unitary_shimura.standard_modules
-/
theorem standard_modules
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ z h Z, ν z (Q.adjoint h Z) = ν z Z) (hν₀ : ∀ z U, ν z (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' (A s).positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (he₁ : OppositeExponents (I).compatible ((A t).positiveDirections (-a))
      ((A s).positiveDirections a) (e.b a) χ)
    (hb₂ : ExcludesRay ((D₂).differential (e.b (-a)))
      ((D₂).differential '' (A t).positiveDirections (-a)) χ₂ (LinearMap.ker (ε₂).toLinearMap))
    (he₂ : OppositeExponents (D₋).compatible ((A s).positiveDirections (- -a))
      ((A t).positiveDirections (-a)) (e.b (-a)) χ₂)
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
  choose σ h using fun i ↦ (A i).exists_compact_family ν (fun _ ↦ d) (fun _ ↦ hτ) hν hν₀
  have hy : ξ ∈ leviSpace P₀ R := (mem_leviSpace _ _ _).mpr hξ.2.1
  obtain ⟨hα,h₁⟩ := wall_extension hy j α he
  rw [hw] at h₁
  have hp := chamber_interval
    (fun i : ↥(relativeWalls P₀ R ξ) ↦ i.val) Subtype.val_injective
    ⟨ξ,hy⟩ (relative_wall_one P₀ R ξ hy) (fun i : RelativeChamber P₀ R ξ ↦ i.val)
    Subtype.val_injective SignChamber.exists_point SignChamber.of_regular
  obtain ⟨D,hD,hL⟩ := ordinary_galleries (C := fun i : RelativeChamber P₀ R ξ ↦ i.val)
    s t A hτ ho (hν o) (hν₀ o) had hω hb he₁ hb₂ he₂ hg hα h₁
    (fun i k ↦ (hp i k).mpr) (fun _ ↦ by rw [hs]; exact Finset.empty_subset _)
    (fun _ ↦ by rw [ht]; exact Finset.subset_univ _) hl haff hop h hst
  exact ⟨σ,h,D,hD,(fun n u v h₀ hu hℓ ↦
    weyl_product (w := fun i ↦ (u i).val) (v := v) (n := n)
      (Q := fun i ↦ weylChambers hξ (u i)) h₀ hu hℓ
      (fun i _ ↦ weylChambers_spec hξ _ (u i).property) D hD.identity hD.product),hL⟩

end Langlands.RealCoveringGroups.StandardIntegral
