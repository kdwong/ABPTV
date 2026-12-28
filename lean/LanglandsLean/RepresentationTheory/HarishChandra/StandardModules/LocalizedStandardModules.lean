import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.DualizingStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellExpansion
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneIwasawa
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualAdmissible
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.NonzeroCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellNonvanishing

/-! # Standard operators from localization and the infinitesimal Iwasawa decomposition -/

noncomputable section

open scoped Classical
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l u : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

universe u₀ u₁

set_option maxHeartbeats 4500000 in
/-- The two initial inductions need only be finitely generated over the
ambient Lie algebra. A spanning statement for localized tensors on the
minimal cells suffices for the entire long-image and factorization theorem.

Blueprint: unitary_shimura.localized_standard_modules
-/
theorem localized_standard_modules [Module.Finite ℂ g]
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ z h Z, ν z (Q.adjoint h Z) = ν z Z) (hν₀ : ∀ z U, ν z (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hω₀ : ω.re = 0) (hνx : (ν o a).re = x ξ)
    (hρ : (halfTrace (A s).r ((A s).t a)).re = x (restrictedHalfSum P₀ b m))
    (hx : IsParabolicallyPositive P₀.flip b.flip R x)
    (hm : ∀ (v : P₀.weylGroup) i, m (P₀.weylGroupToPerm v i) = m i)
    (M₁ : Set l) (Z₁ : Module.Dual ℝ X → l)
    (hc₁ : ∀ i j, ⁅Z₁ i,Z₁ j⁆ = 0)
    (hM₁ : ∀ Y ∈ M₁, ∃ (i : ι₀) (c : ℝ), 0 < c ∧ b.IsPos i ∧
      P₀.coroot i ∈ Submodule.span ℝ (P₀.coroot '' R) ∧
      ∀ y : Module.Dual ℝ X, ⁅Z₁ y,Y⁆ = ((c * y (P₀.root i) : ℝ) : ℂ) • Y)
    (ht₁ : HasTemperedExponents P₀ R ρM (fun y ↦ dualLie hτ (Z₁ y)) (dualLie hτ '' M₁))
    (he₁ : Bruhat.HasCellFiltration.{u₁} P₀ b R m ξ ρM x (fun y ↦ dualLie hτ (Z₁ y)) (dualLie hτ '' M₁)
      ((D₊).differential (e.b a)) ((D₊).differential '' (A s).positiveDirections a ∪ (D₊).differential '' (e.b '' M₁))
      (LinearMap.ker (ε).toLinearMap))
    (i : u →ₗ⁅ℂ⁆ g)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ ((A s).positiveDirections a ∪ e.b '' M₁))
    (S : Submodule ℂ g)
    (hcen : ∀ Z ∈ center ℂ g, Z ∈ LinearMap.range i.toLinearMap ⊔
      LinearMap.range P.embedding.toLinearMap ⊔ P.adjoint.invariants)
    (hsum : ∀ X, ∃ (Y : u) (Z : P.group.Lie) (B : g), B ∈ S ∧ X = i Y + P.embedding Z + B)
    (hK : ∀ B ∈ S, ∀ Z, killingForm ℂ g B (P.embedding Z) = 0)
    (hU : ∀ B ∈ S, ∀ Y, killingForm ℂ g B (i Y) = 0)
    (hab : ∀ B ∈ S, ∀ C ∈ S, ⁅B,C⁆ = 0)
    (hss : ∀ B ∈ S, (ad ℂ g B).IsSemisimple)
    (H₀ : g) (S₀ : Set g) (hs₀ : Set.range i ⊆ Submodule.span ℂ S₀)
    (hp₀ : ∀ X ∈ S₀, ∃ (Y : g) (Z : P.group.Lie) (n : ℕ), 0 < n ∧ X + Y = P.embedding Z ∧
      ⁅H₀,X⁆ = (n : ℂ) • X ∧ ⁅Y,H₀⁆ = (n : ℂ) • Y)
    (hg : IsFinitelyGeneratedLieAction (D₊).differential)
    (hf : IsFinitelyGeneratedLieAction (I).differential)
    (c c' : PairEmbedding P P)
    (hk : ∀ k, c.i (c'.i k) = k) (hc : ∀ X, c.b (c'.b X) = X)
    (b₀ : H ≃* H) (t₀ : p t ≃ₗ⁅ℂ⁆ p s) (f : l →ₗ⁅ℂ⁆ l) (hin : Function.Injective f)
    (hH : ∀ h, c.i (e.i h) = e.i (b₀ h)) (ht₀ : ∀ Y, c.b ((A t).j Y) = (A s).j (t₀ Y))
    (hr : ∀ Y, (A s).r (t₀ Y) = f ((A t).r Y)) (hn : ∀ X, ν o (f X) = -(ν o X))
    (α₀ : (finitePart τ.dual).toSubmodule ≃ₗ[ℂ] E)
    (hα₀ : ∀ h x, α₀ (dual τ (b₀ h) x) = τ h (α₀ x))
    (hα₀' : ∀ X x, α₀ (dualLie hτ (f X) x) = d X (α₀ x))
    (hd : ∀ J : GK.{max κ γ v} P, P.group.FiniteMultiplicities J.compact →
      J.obj.ρ.IsIrreducible → Nonempty (Representation.Equiv J.obj.ρ
        ((joint (dual J.compact) (dualLie J.compatible)).comp (inclusion c.i c.b))))
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (j : leviSpace P₀ R → Ω)
    (hw : j ⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ = w)
    (α : ↥(relativeWalls P₀ R ξ) → Module.Dual ℂ Ω)
    (he : ∀ t y, α t (j y) = ((t.val y : ℝ) : ℂ))
    (hl : IsGradingLine e a (fun t : ℂ ↦ ν (t • w)))
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hstage : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallStage.{u₀} (A i) (A k) ν (α r))) :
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
  have hj := regular_restriction (G := P.group) (D := Q.group) e.i e.pull e.point
  have ha := finite_multiplicities P e.i (A s).j (A s).r (dualCharacter (ν o))
    (dual τ) (dualLie hτ) (A s).sum hj Q.reductive (dual_admissible Q.reductive hτ.1 had)
  have hD : IsHarishChandraModule P (D₊).compact (D₊).differential :=
    ⟨(D₊).compatible,ha,hg⟩
  have hgood := Osborne.good_iwasawa i hD S hcen hsum hK hU hab hss
  have hu := hgood.finite
  have := dual_nontrivial hτ
  have hq := (A s).evaluation_onto (dualCharacter (ν o)) (contragredient hτ)
    (fun k Y ↦ congrArg Neg.neg (hν o k Y))
    (fun Y ↦ (congrArg Neg.neg (hν₀ o Y)).trans neg_zero)
  have : Nontrivial (D₊).obj := hq.nontrivial
  have hz₁ := he₁.nonzero_inducing (by
    have hn := hgood.nonzero_coinvariants (D₊).compatible H₀ S₀ hs₀ hp₀
    have hu₀ := congrArg (Submodule.map (D₊).differential.toLinearMap) hi
    rw [Submodule.map_span,Submodule.map_span,← Set.range_comp,Set.image_union] at hu₀
    intro hh
    exact hn ((congrFun (power_eq_of_span hu₀) 1).trans hh))
  have hb := he₁.expansion ((A s).stable_evaluation_kernel (τ := dual τ) (d := dualLie hτ)
    (dualCharacter (ν o)) a)
  exact dualizing_standard_modules s t A hτ ho hν hν₀ had hω hω₀ hνx hρ hx hm
    M₁ Z₁ hz₁ hc₁ hM₁ ht₁ hb i hi hu hf
    c c' hk hc b₀ t₀ f hin hH ht₀ hr hn α₀ hα₀ hα₀' hd
    hξ hs ht j hw α he hl haff hop hstage

end Langlands.RealCoveringGroups.StandardIntegral
