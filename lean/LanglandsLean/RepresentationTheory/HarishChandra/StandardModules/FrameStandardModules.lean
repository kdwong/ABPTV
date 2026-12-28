import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FrameLong
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.HeadGalleries
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.WallGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ComplexWalls
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylChambers
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberIntervals

/-! # The image and Weyl products for general tempered standard modules -/

noncomputable section

open scoped Classical
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l u u' : Type*}
  [LieRing u'] [LieAlgebra ℂ u'] [Module.Finite ℂ u'] [LieModule.IsNilpotent u' u'] [Group H] [Group K]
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
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ ρM : X}
variable
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (s t : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))
  (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

universe u₀ w₀ w₁ w₂

variable {i : u →ₗ⁅ℂ⁆ g} {i' : u' →ₗ⁅ℂ⁆ g} {N M : Set l}

set_option maxHeartbeats 10000000 in
/-- Langlands quotient and normalized products for all tempered inducing data
with the indicated real group structures.

Blueprint: unitary_shimura.frame_standard_modules
-/
theorem frame_standard_modules [Module.Finite ℂ g]
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ z h Z, ν z (Q.adjoint h Z) = ν z Z) (hν₀ : ∀ z U, ν z (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (C : CartanChamber.{w₀} b R (A s) a i N)
    (F : CartanChamber.{w₁} b R (A t) (-a) i' M)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hd : ∀ y : Module.Dual ℝ X, (-ν o (C.H₀ (y,0)) + halfTrace (A s).r ((A s).t (C.H₀ (y,0))) -
      C.r (y,0)).re = -y ξ - y ρM)
    (hd' : ∀ y : Module.Dual ℝ X, (ν o (F.H₀ (y,0)) + halfTrace (A t).r ((A t).t (F.H₀ (y,0))) -
      F.r (y,0)).re = -y ξ - y ρM)
    (htPos : HasTemperedExponents P₀ R ρM (fun y ↦ dualLie hτ (C.H₀ (y,0))) (dualLie hτ '' N))
    (htNeg : HasTemperedExponents P₀ R ρM (fun y ↦ d (F.H₀ (y,0))) (d '' M))
    {negRoots posRoots : Set g} {b₀ : g}
    (hm : PositivePerturbation negRoots (-(e.b a)) (-b₀)) (hn : PositivePerturbation posRoots (e.b a) b₀)
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots)
    (hF : ∀ t : ℝ, 0 < t → Nonempty (OppositeFrame.{w₂} P negRoots i (-(e.b a) + (t : ℂ) • (-b₀))))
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
  obtain ⟨hV,hD,T,htn,hk',hi₀,hu'⟩ := frame_long (ν o) hτ ho hl (hν o) (hν₀ o)
    had C F hξ hd hd' htPos htNeg hm hn hi hi' hF
  choose σ h using fun i ↦ (A i).exists_compact_family ν (fun _ ↦ d) (fun _ ↦ hτ) hν hν₀
  have hy : ξ ∈ leviSpace P₀ R := (mem_leviSpace _ _ _).mpr hξ.2.1
  obtain ⟨hα,h₁⟩ := wall_extension hy j α he
  rw [hw] at h₁
  have hp := chamber_interval
    (fun i : ↥(relativeWalls P₀ R ξ) ↦ i.val) Subtype.val_injective
    ⟨ξ,hy⟩ (relative_wall_one P₀ R ξ hy) (fun i : RelativeChamber P₀ R ξ ↦ i.val)
    Subtype.val_injective SignChamber.exists_point SignChamber.of_regular
  have hst' := (wall_generation (C := fun i : RelativeChamber P₀ R ξ ↦ i.val)
    s A hτ (hν o) (hν₀ o) had hV.2.2 hD.2.2 h₁
    (fun i ↦ (hp s i).mpr (by rw [hs]; exact Finset.empty_subset _)) haff h hstage).2
  obtain ⟨D,hD,hL⟩ := head_galleries (C := fun i : RelativeChamber P₀ R ξ ↦ i.val)
    s t A hτ ho had T htn hk' hi₀ hu' hα h₁
    (fun i k ↦ (hp i k).mpr) (fun _ ↦ by rw [hs]; exact Finset.empty_subset _)
    (fun _ ↦ by rw [ht]; exact Finset.subset_univ _) hl haff hop h hst'
  exact ⟨σ,h,D,hD,(fun n u v h₀ hu hℓ ↦
    weyl_product (w := fun i ↦ (u i).val) (v := v) (n := n)
      (Q := fun i ↦ weylChambers hξ (u i)) h₀ hu hℓ
      (fun i _ ↦ weylChambers_spec hξ _ (u i).property) D hD.identity hD.product),hL⟩

end Langlands.RealCoveringGroups.StandardIntegral
