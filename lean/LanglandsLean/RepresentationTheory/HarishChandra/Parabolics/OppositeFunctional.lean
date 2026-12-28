import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.AdmissibleIntegral

/-! # Opposite parabolic covariance of the open cell integral -/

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

set_option maxHeartbeats 1400000 in
/-- A weak integral representing the leading coefficient determines a
unique morphism for the opposite parabolic. Its linearity, equivariance
and nonvanishing follow from the hypotheses on scalar matrix coefficients.

Blueprint: unitary_shimura.opposite_functional
-/
theorem opposite_functional (ht : ∀ Z, r (t Z) = Z) (a : p)
    (ha : ∀ k, P.adjoint (i k) (j a) = j a) (ha' : ∀ Z, ⁅a, t Z⁆ = 0)
    (hs : LinearMap.ker r.toLinearMap ≤ Submodule.span ℂ
      {Y : p | r Y = 0 ∧ ∃ c : ℝ, c < 0 ∧ ⁅a, Y⁆ = (c : ℂ) • Y})
    (e : F →ₗ[ℂ] Module.Dual ℂ E)
    (hk : ∀ k f x, e (dual ρ (i k)⁻¹ f) x = e f (τ k x))
    (hd : ∀ Z f x, e (-(dualLie h (j (t Z)) f)) x = e f (D (t Z) x))
    {m : V →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ} {s : ℝ → ℂ} {μ : Measure N}
    {c : ℝ → N → N} {B : V → F → N → N → ℂ}
    (hm : IsAnalyticCoefficient (σ (j a)) (F).subtype.flip m)
    (ho : OpenCellFormula m s μ c B)
    (hw : ∀ v, ∃ x, ∀ f, e f x = ∫ n, B v f n 1 ∂μ)
    (hne : ∃ v f, (∫ n, B v f n 1 ∂μ) ≠ 0) :
    ∃! β : IntertwiningMap ((X).comp J) M, β ≠ 0 ∧
      ∀ v f, e f (β v) = ∫ n, B v f n 1 ∂μ := by
  refine leading_functional h i j r t ν τ d ht a hs e hk hd ho.pairing
    (ho.pairing_group h i (j a) ha hm) ?_ ?_ hw hne
  · intro Z v f
    apply hm.limit_commute (L := fun x f ↦ ho.pairing x f) ho.leading (σ (j (t Z))) _ f
      (-(dualLie h (j (t Z)) f)) _ v
    · intro x
      have hz : ⁅σ (j a), σ (j (t Z))⁆ = 0 := by
        rw [← σ.map_lie, ← j.map_lie, ha', map_zero, map_zero]
      rw [Ring.lie_def, sub_eq_zero] at hz
      exact LinearMap.congr_fun hz x
    · intro x
      exact (neg_neg (f.val (σ (j (t Z)) x))).symm
  · intro Y _ z hz hY v f
    apply hm.limit_negative (L := fun x f ↦ ho.pairing x f) ho.leading (σ (j Y)) z hz _
      f (-(dualLie h (j Y) f)) _ v
    · intro x
      have hw : ⁅σ (j a), σ (j Y)⁆ = (z : ℂ) • σ (j Y) := by
        rw [← σ.map_lie, ← j.map_lie, hY, map_smul, map_smul]
      rw [Ring.lie_def, sub_eq_iff_eq_add'] at hw
      exact LinearMap.congr_fun hw x
    · intro x
      exact (neg_neg (f.val (σ (j Y) x))).symm

end Langlands.RealCoveringGroups
