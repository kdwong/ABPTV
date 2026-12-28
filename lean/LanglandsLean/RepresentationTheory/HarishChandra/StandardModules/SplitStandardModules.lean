import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.RestrictedStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.Families.ComplexSplitFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.WallLeviStage

/-! # Standard operators on the complexified split parameter space -/

noncomputable section

open scoped Classical
open TensorProduct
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
  {a : l}

variable {ι₀ : Type} {X Y : Type*} [Fintype ι₀]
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

universe u₀ w₀ w₁

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}
variable {i : u →ₗ⁅ℂ⁆ g} {i' : u' →ₗ⁅ℂ⁆ g} {N M : Set l}

local notation "Ω₀" => (ℂ ⊗[ℝ] (leviSpace P₀ R))

set_option maxHeartbeats 12500000 in
/-- The canonical head, opposite socle, and simultaneous Weyl factorizations.

Blueprint: unitary_shimura.split_standard_modules
-/
theorem split_standard_modules [Module.Finite ℂ g] [Module.Finite ℝ X]
    (ho : Opposite (A s) (A t) a)
    (ν₀ : LieCharacter ℂ l)
    (hν : ∀ h Z, ν₀ (Q.adjoint h Z) = ν₀ Z) (hν₀ : ∀ U, ν₀ (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (C : CartanChamber.{w₀} b R (A s) a i N)
    (F : CartanChamber.{w₁} b R (A t) (-a) i' M)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (J : leviSpace P₀ R →ₗ[ℝ] l)
    (hJ : ∀ y (X : l), ⁅J y,X⁆ = 0)
    (hfix : ∀ y h, Q.adjoint h (J y) = J y)
    (hperp : ∀ y Z, killingForm ℂ g (e.b (J y)) (P.embedding Z) = 0)
    (ha : J ⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ = a)
    (hd : ∀ y : Module.Dual ℝ X, (-(ν₀ (C.H₀ (y,0)) +
      killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0)))) + halfTrace (A s).r ((A s).t (C.H₀ (y,0))) -
      C.r (y,0)).re = -y ξ - y ρM)
    (hd' : ∀ y : Module.Dual ℝ X, (ν₀ (F.H₀ (y,0)) +
      killingForm ℂ g (e.b a) (e.b (F.H₀ (y,0))) + halfTrace (A t).r ((A t).t (F.H₀ (y,0))) -
      F.r (y,0)).re = -y ξ - y ρM)
    (htPos : HasTemperedExponents P₀ R ρM (fun y ↦ dualLie hτ (C.H₀ (y,0))) (dualLie hτ '' N))
    (htNeg : HasTemperedExponents P₀ R ρM (fun y ↦ d (F.H₀ (y,0))) (d '' M))
    {negRoots posRoots : Set g} {S : SplitCartan P b Z}
    (B : RestrictedIwasawa S negRoots posRoots) (hS : S.A F.x = -e.b a)
    (hstab : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots)
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hstage : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallLevi.{u₀} (A i) (A k) (splitExtension J) (complexWall r.val))) :
    let o : Ω₀ := 1 ⊗ₜ[ℝ] (⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ : leviSpace P₀ R)
    let ν := gradingTwist (splitExtension_family (e := e) J hJ hfix hperp) ν₀
    ∃ (σ : RelativeChamber P₀ R ξ → Ω₀ → g →ₗ⁅ℂ⁆ Module.End ℂ V₀)
      (h : ∀ i, IsCompactFamily (ρ := ρ₀) (i := e.i) P (A i).j (A i).r
        ν (fun _ ↦ d) (σ i) ev₀) (D : ∀ i k, Hom ρ₀ (σ i o) ρ₀ (σ k o)),
      IsStandardSystem ρ₀ σ (fun i ↦ i.val) o o D ∧
      (∀ (n : ℕ) (u : ℕ → {g : P₀.weylGroup // ∀ i ∈ R, P₀.weylGroupToPerm g i ∈ b.support})
          (v : ℕ → P₀.weylGroup),
        (u 0).val = 1 → (∀ i < n, (u (i+1)).val = v i * (u i).val) →
        (inversions P₀ b (u n).val).ncard = ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
        let F := fun i ↦ weylChambers hξ (u i)
        D (F 0) (F n) = string D F n) ∧
      let T := D s t
      let V := ofActions ((h s).compatible o)
      let O := ofActions ((h t).compatible o)
      T.ker _ _ = V.radical ∧ T.range _ _ = O.socle ∧
      IsGreatest {S : Subrepresentation V.obj.ρ | S ≠ ⊤} (T.ker _ _) ∧
      IsLeast {S : Subrepresentation O.obj.ρ | S ≠ ⊥} (T.range _ _) ∧
      harishChandra P V ∧ harishChandra P V.head ∧ harishChandra P (GK.submodule (X := O) O.socle) ∧
      V.head.obj.ρ.IsIrreducible ∧ O.socle.toRepresentation.IsIrreducible ∧
      (∃! f : Representation.Equiv V.head.obj.ρ O.socle.toRepresentation,
        ∀ v, (f ((GK.projection (X := V) V.radical).hom.hom v)).val = T v) ∧
      (∀ U : Hom ρ₀ (σ s o) ρ₀ (σ t o), ∃! z : ℂ, U = z • T) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ f : IntertwiningMap (joint ρ₀ (σ s o)) π, Function.Surjective f →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T v := by
  intro o ν
  have hJ' : IsSplitFamily e (splitExtension J) := splitExtension_family J hJ hfix hperp
  have hval (Y : l) : ν o Y = ν₀ Y + killingForm ℂ g (e.b a) (e.b Y) := by
    unfold ν o
    rw [gradingTwist_apply,splitExtension_tmul,one_smul,ha]
  refine restricted_standard_modules (o := o) (w := o) (ν := ν)
    s t A hτ ho (gradingTwist_fixed hJ' ν₀ hν) (gradingTwist_compact hJ' ν₀ hν₀)
    had C F hξ ?_ ?_ htPos htNeg B hS hstab hi hi' hs ht
    (fun y ↦ 1 ⊗ₜ[ℝ] y) rfl (fun r ↦ complexWall r.val) ?_ ?_
    (gradingTwist_affine hJ' ν₀) hop ?_
  · intro y
    rw [hval]
    exact hd y
  · intro y
    rw [hval]
    exact hd' y
  · intro r y
    exact (complexWall_tmul r.val 1 y).trans (one_mul _)
  · intro Y
    rw [hval]
    unfold ν
    rw [gradingTwist_zero,add_sub_cancel_left]
  intro i k r hik hr
  obtain ⟨L⟩ := hstage i k r hik hr
  exact L.stage hJ' ν₀ hν hν₀

end Langlands.RealCoveringGroups.StandardIntegral
