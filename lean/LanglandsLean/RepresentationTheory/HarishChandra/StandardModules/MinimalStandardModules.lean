import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.VanishingGalleries
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.WallGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ComplexWalls
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylChambers
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberIntervals
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedLeading
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.MinimalGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.BidualLeading
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualAdmissible

/-! # Standard operators from the two minimal Jacquet modules -/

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
local notation "N₁" => ((D₊).differential '' (A s).positiveDirections a)
local notation "N₂" => ((O).differential '' (A t).positiveDirections (-a))
local notation "χ₂" => (halfTrace (A t).r ((A t).t (-a)) - dualCharacter (ν o) (-a) - ω)


local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

universe u₀

set_option maxHeartbeats 12200000 in
/-- Standard operators and the irreducible long image from the two
minimal Bruhat expansions, the ordinary tempered criterion on the
Levi, and pairings for minimal parabolics. Neither separation nor
admissibility of restriction to a larger Levi is assumed.

Blueprint: unitary_shimura.minimal_standard_modules
-/
theorem minimal_standard_modules [Module.Finite ℂ g]
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ z h Z, ν z (Q.adjoint h Z) = ν z Z) (hν₀ : ∀ z U, ν z (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hω₀ : ω.re = 0) (hνx : (ν o a).re = x ξ)
    (hρ : (halfTrace (A s).r ((A s).t a)).re = x (restrictedHalfSum P₀ b m))
    (hx : IsParabolicallyPositive P₀.flip b.flip R x)
    (hm : ∀ (v : P₀.weylGroup) i, m (P₀.weylGroupToPerm v i) = m i)
    (M₁ : Set l) (Z₁ : Module.Dual ℝ X → l)
    (hz₁ : power (dualLie hτ '' M₁) 1 ≠ ⊤)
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
    (hz₂ : power (d '' M₂) 1 ≠ ⊤)
    (hf₂ : Module.Finite ℂ (E ⧸ power (d '' M₂) 1))
    (hc₂ : ∀ i j, ⁅Z₂ i,Z₂ j⁆ = 0)
    (hM₂ : ∀ Y ∈ M₂, ∃ (i : ι₀) (c : ℝ), 0 < c ∧ b.IsPos i ∧
      P₀.coroot i ∈ Submodule.span ℝ (P₀.coroot '' R) ∧
      ∀ y : Module.Dual ℝ X, ⁅Z₂ y,Y⁆ = ((c * y (P₀.root i) : ℝ) : ℂ) • Y)
    (ht₂ : HasTemperedExponents P₀ R ρM (fun y ↦ d (Z₂ y)) (d '' M₂))
    (he₂ : HasBruhatExpansion P₀ b R m ξ ρM x (fun y ↦ d (Z₂ y)) (d '' M₂)
      ((O).differential (e.b (-a))) (N₂ ∪ (O).differential '' (e.b '' M₂))
      (LinearMap.ker (ε₀).toLinearMap))
    (hp₁ : HasMinimalPairings (I).compatible
      ((A t).positiveDirections (-a) ∪ e.b '' M₂)
      ((A s).positiveDirections a ∪ e.b '' M₁) (e.b a))
    (hp₂ : HasMinimalPairings (D₋).compatible
      ((A s).positiveDirections a ∪ e.b '' M₁)
      ((A t).positiveDirections (-a) ∪ e.b '' M₂) (e.b (-a)))
    (hg : IsFinitelyGeneratedLieAction (I).differential ∨
      HasReversePairing (I).compatible
        ((A t).positiveDirections (-a) ∪ e.b '' M₂)
        ((A s).positiveDirections a ∪ e.b '' M₁) (e.b a))
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (j : leviSpace P₀ R → Ω)
    (hw : j ⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ = w)
    (α : ↥(relativeWalls P₀ R ξ) → Module.Dual ℂ Ω)
    (he : ∀ t y, α t (j y) = ((t.val y : ℝ) : ℂ))
    (hl : IsGradingLine e a (fun t : ℂ ↦ ν (t • w)))
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hst : (∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallInduction.{u₀} (A i) (A k) ν τ d (α r) o)) ∨
      (IsFinitelyGeneratedLieAction (D₊).differential ∧
        ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
          Nonempty (WallStage.{u₀} (A i) (A k) ν (α r)))) :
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
  have hb := tempered_leading (A := A s) (a := a) hξ hx hm
    (dualCharacter (ν o)) (dual τ) (dualLie hτ) M₁ Z₁ hf₁ hc₁ hM₁ ht₁ he₁ hχ
  have hb' := tempered_leading (A := A t) (a := -a) hξ hx hm
    (ν o) τ d M₂ Z₂ hf₂ hc₂ hM₂ ht₂ he₂ hχ₂
  have hb₂ := (A t).bidual_leading (ν o) hτ had (hν o) (hν₀ o) hb'
  have hr (M : Set l) (Z : Module.Dual ℝ X → l)
      (hM : ∀ Y ∈ M, ∃ (i : ι₀) (c : ℝ), 0 < c ∧ b.IsPos i ∧
        P₀.coroot i ∈ Submodule.span ℝ (P₀.coroot '' R) ∧
        ∀ y : Module.Dual ℝ X, ⁅Z y,Y⁆ = ((c * y (P₀.root i) : ℝ) : ℂ) • Y) :
      ∀ Y ∈ M, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y := by
    intro Y hY
    obtain ⟨i,c,hc,_,_,h⟩ := hM Y hY
    refine ⟨_,_,?_,h (P₀.coroot' i)⟩
    rw [P₀.root_coroot'_eq_pairing,P₀.pairing_same]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hc.ne' two_ne_zero)
  have hg' : IsFinitelyGeneratedLieAction (I).differential := by
    rcases hg with hg|hr'
    · exact hg
    exact (minimal_generation (A s) (ν o) hτ (hν o) (hν₀ o) had hω _
      M₁ (hr M₁ Z₁ hM₁) hz₁ hb hp₁ hr').2
  have hv := leading_vanishing (A s) (A t) (ν o) hτ ho (hν o) (hν₀ o)
    had hω M₂ _ (hr M₂ Z₂ hM₂) hz₂ hb (hp₁.compare _)
  have := dual_irreducible hτ had
  have hd := dual_admissible Q.reductive hτ.1 had
  have hω' (f : (finitePart τ.dual).toSubmodule) : dualLie hτ (-a) f = ω • f := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    change -f.val (d (-a) x) = ω * f.val x
    rw [map_neg, LinearMap.neg_apply, hω, map_neg, neg_neg, map_smul, smul_eq_mul]
  have hv' := leading_vanishing (A t) (A s) (dualCharacter (ν o)) (contragredient hτ)
    ho.symm (fun k Z ↦ congrArg Neg.neg (hν o k Z))
    (fun Y ↦ (congrArg Neg.neg (hν₀ o Y)).trans neg_zero)
    hd hω' M₁ _ (hr M₁ Z₁ hM₁) hz₁ hb₂ (by rw [neg_neg]; exact hp₂.compare _)
  choose σ h using fun i ↦ (A i).exists_compact_family ν (fun _ ↦ d) (fun _ ↦ hτ) hν hν₀
  have hy : ξ ∈ leviSpace P₀ R := (mem_leviSpace _ _ _).mpr hξ.2.1
  obtain ⟨hα,h₁⟩ := wall_extension hy j α he
  rw [hw] at h₁
  have hp := chamber_interval
    (fun i : ↥(relativeWalls P₀ R ξ) ↦ i.val) Subtype.val_injective
    ⟨ξ,hy⟩ (relative_wall_one P₀ R ξ hy) (fun i : RelativeChamber P₀ R ξ ↦ i.val)
    Subtype.val_injective SignChamber.exists_point SignChamber.of_regular
  have hst' : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallInduction.{u₀} (A i) (A k) ν τ d (α r) o) := by
    rcases hst with hst|⟨hdual,hstage⟩
    · exact hst
    exact (wall_generation (C := fun i : RelativeChamber P₀ R ξ ↦ i.val)
      s A hτ (hν o) (hν₀ o) had hg' hdual h₁
      (fun i ↦ (hp s i).mpr (by rw [hs]; exact Finset.empty_subset _)) haff h hstage).2
  obtain ⟨D,hD,hL⟩ := vanishing_galleries (C := fun i : RelativeChamber P₀ R ξ ↦ i.val)
    s t A hτ ho (hν o) (hν₀ o) had hv hv' hg' hα h₁
    (fun i k ↦ (hp i k).mpr) (fun _ ↦ by rw [hs]; exact Finset.empty_subset _)
    (fun _ ↦ by rw [ht]; exact Finset.subset_univ _) hl haff hop h hst'
  exact ⟨σ,h,D,hD,(fun n u v h₀ hu hℓ ↦
    weyl_product (w := fun i ↦ (u i).val) (v := v) (n := n)
      (Q := fun i ↦ weylChambers hξ (u i)) h₀ hu hℓ
      (fun i _ ↦ weylChambers_spec hξ _ (u i).property) D hD.identity hD.product),hL⟩

end Langlands.RealCoveringGroups.StandardIntegral
