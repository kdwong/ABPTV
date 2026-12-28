import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealCartanForm
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompatibleCartans
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitMetricDual

/-! # The real Killing dual of the entire split Cartan -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

section

variable (C : CartanRootData b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2500000 in
/-- The duality and signs apply simultaneously to all real inducing parameters.

Blueprint: unitary_shimura.chamber_metric
-/
theorem CartanRootData.metric_dual [Finite ι] [R.IsRootSystem] [R.IsCrystallographic] :
    ∃ B : X ≃ₗ[ℝ] Dual ℝ X,
      (∀ μ y, killingForm ℂ g (e.b (C.H₀ (B μ,0))) (e.b (C.H₀ (y,0))) = (y μ : ℂ)) ∧
      ∀ i : b.support, ∃ d : ℝ, 0 < d ∧ ∀ μ,
        2 * R.toLinearMap μ (R.coroot i) = d * (B μ) (R.root i) := by
  have := P.finite
  obtain ⟨ha,hc,_,hr⟩ := C.coordinates
  obtain ⟨B,hB⟩ := C.positive_base
  let κ := LieModule.traceForm ℂ C.t C.s
  have hd (l : b.support) : ∃ d : ℝ, 0 < d ∧ ∀ x,
      2 * κ (C.Z (x,0)) (C.Z (R.coroot' l,0)) = (d : ℂ) * (x (R.root l) : ℂ) := by
    obtain ⟨d,hp,h⟩ := restricted_length (b := b) B C.Z hB C.restricted l
    obtain ⟨k,hk⟩ := C.simple l
    have h₁ := split_representative_isometry (R := R) (P := P) C.j C.injective C.hj C.Z C.hZ l hk
    refine ⟨d,hp,fun x ↦ ?_⟩
    have h₂ := split_coroot_dual R l C.Z κ ha hc h₁ x
    unfold κ at h₂ ⊢
    rw [LieModule.traceForm_comm,h₂,h]
  obtain ⟨T,⟨hT,h⟩,_⟩ := split_metric_dual (b := b) (fun x ↦ C.Z (x,0)) κ ha hc
    (fun x y ↦ real_cartan_form _ _ (hr x) (hr y)) hd
  refine ⟨T,fun μ y ↦ ?_,h⟩
  rw [← C.hZ,← C.hZ]
  exact (ideal_killing C.j C.injective C.hj _ _).trans (hT μ y)

end

section

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.chamber_metric
-/
theorem CartanPresentation.metric_dual [Finite ι] [R.IsRootSystem] [R.IsCrystallographic] :
    ∃ B : X ≃ₗ[ℝ] Dual ℝ X,
      (∀ μ y, killingForm ℂ g (e.b (C.H₀ (B μ,0))) (e.b (C.H₀ (y,0))) = (y μ : ℂ)) ∧
      ∀ i : b.support, ∃ d : ℝ, 0 < d ∧ ∀ μ,
        2 * R.toLinearMap μ (R.coroot i) = d * (B μ) (R.root i) :=
  C.toCartanRootData.metric_dual

end

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2500000 in
/-- The duality and signs apply simultaneously to all real inducing parameters.

Blueprint: unitary_shimura.chamber_metric
-/
theorem CartanChamber.metric_dual [Finite ι] [R.IsRootSystem] [R.IsCrystallographic] :
    ∃ B : X ≃ₗ[ℝ] Dual ℝ X,
      (∀ μ y, killingForm ℂ g (e.b (C.H₀ (B μ,0))) (e.b (C.H₀ (y,0))) = (y μ : ℂ)) ∧
      ∀ i : b.support, ∃ d : ℝ, 0 < d ∧ ∀ μ,
        2 * R.toLinearMap μ (R.coroot i) = d * (B μ) (R.root i) :=
  C.toCartanPresentation.metric_dual

end Langlands.RealCoveringGroups.StandardIntegral
