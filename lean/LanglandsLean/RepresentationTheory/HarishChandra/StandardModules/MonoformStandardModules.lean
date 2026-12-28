import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.HeadGalleries
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.DualizingTransport
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.WallGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ComplexWalls
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylChambers
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberIntervals

/-! # Standard operators from a monoform contragredient induction -/

noncomputable section

open scoped Classical
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l : Type*} [Group H] [Group K]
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
  (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
local notation "I" => (Parabolic.induction (A s).r (ν o) τ d P e.i (A s).j)
local notation "D₊" => (Parabolic.induction (A s).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A s).j)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

universe u₀

set_option maxHeartbeats 12200000 in
/-- The long image, universal quotient, and exact products for admissible
Weyl factorizations, using monoformness and a dualizing
automorphism of the pair.

Blueprint: unitary_shimura.monoform_standard_modules
-/
theorem monoform_standard_modules [Module.Finite ℂ g]
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ z h Z, ν z (Q.adjoint h Z) = ν z Z) (hν₀ : ∀ z U, ν z (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hm' : IsMonoform (D₊).obj.ρ)
    (hdual : IsFinitelyGeneratedLieAction (D₊).differential)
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
  obtain ⟨T,hk',_,_,hi',hu'⟩ := dualizing_of_monoform (A s) (A t) (ν o) hτ
    c c' (hν o) (hν₀ o) had hm' hf hk hc b₀ t₀ f hin hH ht₀ hr hn α₀ hα₀ hα₀' hd
  have htn : T ≠ 0 := fun heq ↦ hk'.1 (top_unique fun v _ ↦ DFunLike.congr_fun heq v)
  choose σ h using fun i ↦ (A i).exists_compact_family ν (fun _ ↦ d) (fun _ ↦ hτ) hν hν₀
  have hy : ξ ∈ leviSpace P₀ R := (mem_leviSpace _ _ _).mpr hξ.2.1
  obtain ⟨hα,h₁⟩ := wall_extension hy j α he
  rw [hw] at h₁
  have hp := chamber_interval
    (fun i : ↥(relativeWalls P₀ R ξ) ↦ i.val) Subtype.val_injective
    ⟨ξ,hy⟩ (relative_wall_one P₀ R ξ hy) (fun i : RelativeChamber P₀ R ξ ↦ i.val)
    Subtype.val_injective SignChamber.exists_point SignChamber.of_regular
  have hst' := (wall_generation (C := fun i : RelativeChamber P₀ R ξ ↦ i.val)
    s A hτ (hν o) (hν₀ o) had hf hdual h₁
    (fun i ↦ (hp s i).mpr (by rw [hs]; exact Finset.empty_subset _)) haff h hstage).2
  obtain ⟨D,hD,hL⟩ := head_galleries (C := fun i : RelativeChamber P₀ R ξ ↦ i.val)
    s t A hτ ho had T htn hk' hi' hu' hα h₁
    (fun i k ↦ (hp i k).mpr) (fun _ ↦ by rw [hs]; exact Finset.empty_subset _)
    (fun _ ↦ by rw [ht]; exact Finset.subset_univ _) hl haff hop h hst'
  exact ⟨σ,h,D,hD,(fun n u v h₀ hu hℓ ↦
    weyl_product (w := fun i ↦ (u i).val) (v := v) (n := n)
      (Q := fun i ↦ weylChambers hξ (u i)) h₀ hu hℓ
      (fun i _ ↦ weylChambers_spec hξ _ (u i).property) D hD.identity hD.product),hL⟩

end Langlands.RealCoveringGroups.StandardIntegral
