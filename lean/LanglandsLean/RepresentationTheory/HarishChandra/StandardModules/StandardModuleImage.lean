import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LeadingImage
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.LeadingEquality
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeFunctional

/-! # The long intertwiner and its simple image

The source can be any algebraic realization of a standard module. All
hypotheses on matrix coefficients refer to scalar integrals. The target
is ordinary normalized opposite induction in the category of pair modules.
-/

noncomputable section

open MeasureTheory Filter Representation LieAlgebra
open scoped Topology

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g V E N : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [MeasurableSpace N] [TopologicalSpace N] [One N]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)
  (i : H →* K) (j : p →ₗ⁅ℂ⁆ g)
  (r : p →ₗ⁅ℂ⁆ l) (t : l →ₗ⁅ℂ⁆ p) (ν : LieCharacter ℂ l)
  (τ : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)
  [(joint τ d).IsIrreducible]

set_option quotPrecheck false
local notation "F" => (finitePart ρ.dual).toSubmodule
local notation "D" => action r ν d
local notation "M" => (joint τ (action r ν d))
local notation "X" => (joint ρ σ)
local notation "J" => (inclusion i j)

open PairInduction
attribute [local instance] PairInduction.additive

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The scalar integral formula determines the long operator uniquely.
Every simple quotient is uniquely isomorphic over the source to its image.

Blueprint: unitary_shimura.standard_module_image
-/
theorem standard_module_image (ht : ∀ Z, r (t Z) = Z) (a : p)
    (ha : ∀ k, P.adjoint (i k) (j a) = j a) (ha' : ∀ Z, ⁅a, t Z⁆ = 0)
    (hs : LinearMap.ker r.toLinearMap ≤ Submodule.span ℂ
      {Y : p | r Y = 0 ∧ ∃ c : ℝ, c < 0 ∧ ⁅a, Y⁆ = (c : ℂ) • Y})
    {G : ComplexAffineGroup H} (hG : G.IsReductive)
    (hi : ∀ f, P.group.Regular f → G.Regular (f ∘ i))
    (hτ : G.IsRational τ) (hadm : G.FiniteMultiplicities τ)
    (e : F →ₗ[ℂ] Module.Dual ℂ E)
    (hk : ∀ k f x, e (dual ρ (i k)⁻¹ f) x = e f (τ k x))
    (hd : ∀ Z f x, e (-(dualLie h (j (t Z)) f)) x = e f (D (t Z) x))
    (he : ∀ f : F, (∀ w, e ((joint (HarishChandra.dual ρ) (dualLie h)) w f) = 0) → f = 0)
    {m : V →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ} {s : ℝ → ℂ} {μ : Measure N}
    {c : ℝ → N → N} {B : V → F → N → N → ℂ}
    (hm : IsAnalyticCoefficient (σ (j a)) (F).subtype.flip m)
    (ho : OpenCellFormula m s μ c B)
    (hz : ∀ f, e f = 0 → ∀ v, ∀ᵐ n ∂μ, B v f n 1 = 0)
    (hne : ∃ v f, (∫ n, B v f n 1 ∂μ) ≠ 0) :
    ∃ T : IntertwiningMap X (space P J M).toRepresentation,
      (∀ v f, e f (evaluation P J M (T v)) = ∫ n, B v f n 1 ∂μ) ∧
      (∀ T' : IntertwiningMap X (space P J M).toRepresentation,
        (∀ v f, e f (evaluation P J M (T' v)) = ∫ n, B v f n 1 ∂μ) → T' = T) ∧
      IsGreatest {S : Subrepresentation X | S ≠ ⊤} (T.ker _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ C : Subrepresentation X, C ≠ ⊤ →
        ∀ b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation, b = 0) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ q : IntertwiningMap X π, Function.Surjective q →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (q v)).val = T v := by
  have hw := ho.represented h i hi hG hτ hadm (j a) ha e hk hm hz
  refine leading_image h i j r t ν τ d ht e he ho.pairing hne ?_
    (opposite_functional h i j r t ν τ d ht a ha ha' hs e hk hd hm ho hw hne)
  intro v w f g hfg
  exact hm.leading_eq ho.leading v w f g fun n ↦ by
    have ht := hfg ((FreeMonoid.of (.inr (j a))) ^ n)
    rw [map_pow] at ht
    exact ht

end Langlands.RealCoveringGroups
