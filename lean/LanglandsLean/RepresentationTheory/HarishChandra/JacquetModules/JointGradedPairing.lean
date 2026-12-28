import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPerturbation
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.GradedPairing

/-! # A single invariant pairing along a positive perturbation -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V W : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) (τ : g →ₗ⁅ℂ⁆ End ℂ W)
  {M N : Set g} {a b c d : g}
  (h : PositivePerturbation M a b) (k : PositivePerturbation N c d)

set_option quotPrecheck false
local notation "H" => (positive_stable σ h.interior)
local notation "K" => (positive_stable τ k.interior)

/-- A pairing on the fixed Jacquet spaces intertwining both grading elements.

Blueprint: harish_chandra.joint_graded_pairing
-/
def JointGradedPairing : Prop :=
  ∃ L : finiteJacquet H →ₗ[ℂ] Dual ℂ (finiteJacquet K), Function.Injective L ∧
    (∀ x y, L (h.wallAction σ x) y = L x (k.wallAction τ y)) ∧
    ∀ x y, L (finiteGrading (completedGrading H) x) y =
      L x (finiteGrading (completedGrading K) y)

variable [Module.Finite ℂ (V ⧸ power (σ '' M) 1)]
  [Module.Finite ℂ (W ⧸ power (τ '' N) 1)]

private theorem perturb_action {t : ℝ} (ht : 0 < t)
    (x : finiteJacquet (positive_stable σ (h.positive ht))) :
    let i := LinearEquiv.ofEq _ _ (h.finite_eq σ ht)
    i (finiteGrading (completedGrading (positive_stable σ (h.positive ht))) x) =
      h.wallAction σ (i x) + (t : ℂ) • finiteGrading (completedGrading H) (i x) := by
  apply Subtype.ext
  exact completed_affine (h.stable σ) H (positive_stable σ (h.positive ht))
    (t := (t : ℂ)) (by rw [map_add,map_smul]) x.val

variable {σ τ h k}

set_option maxHeartbeats 1300000 in
/-- No choice or regularity of pairings in the parameter is needed.

Blueprint: harish_chandra.joint_graded_pairing
-/
theorem JointGradedPairing.perturb (p : JointGradedPairing σ τ h k) {t : ℝ} (ht : 0 < t) :
    GradedPairing (positive_stable σ (h.positive ht)) (positive_stable τ (k.positive ht)) := by
  obtain ⟨L,hi,h₁,h₂⟩ := p
  let i := LinearEquiv.ofEq _ _ (h.finite_eq σ ht)
  let j := LinearEquiv.ofEq _ _ (k.finite_eq τ ht)
  refine ⟨j.toLinearMap.dualMap.comp (L.comp i.toLinearMap),?_,?_⟩
  · intro x y he
    refine i.injective (hi (LinearMap.ext fun z ↦ ?_))
    obtain ⟨w,rfl⟩ := j.surjective z
    exact LinearMap.congr_fun he w
  intro x y
  change L (i (finiteGrading (completedGrading (positive_stable σ (h.positive ht))) x)) (j y) =
    L (i x) (j (finiteGrading (completedGrading (positive_stable τ (k.positive ht))) y))
  have hx := perturb_action σ h ht x
  have hy := perturb_action τ k ht y
  dsimp only at hx hy
  rw [hx, hy]
  simpa only [LinearMap.map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    using congrArg₂ (· + ·) (h₁ (i x) (j y))
      (congrArg ((t : ℂ) • ·) (h₂ (i x) (j y)))

end Langlands.HarishChandra.Jacquet
