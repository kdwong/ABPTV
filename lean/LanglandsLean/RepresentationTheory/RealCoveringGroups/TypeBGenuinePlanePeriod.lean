import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCoordinateRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuinePeriodicHalfIntegralWeights

/-! The genuine period of the actual covered coordinate-plane rotations. -/

noncomputable section

open CliffordAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Cl" => CliffordAlgebra Q

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (E : L ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hz : (E C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hx : ∀ l, (C.proj l).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E l) : Module.End ℝ (Fin (n + 1) → ℝ)))

include hz hx in
/-- Each actual coordinate-plane rotation reaches the covering scalar after two pi. -/
theorem typeBCoveredCompactPlaneRotation_two_pi_eq_z (e : U) :
    typeACoveredCompactPlaneRotation C hp e (2 * Real.pi) = C.z := by
  apply E.injective
  apply Subtype.ext
  change (E (typeACoveredCompactPlaneRotation C hp e (2 * Real.pi)) : Cl) = (E C.z : Cl)
  rw [typeACoveredCompact_rotation_clifford (-1) (Or.inr rfl) C hp E hx, hz]
  simp only [show (2 * Real.pi) / 2 = Real.pi by ring, Real.cos_pi, Real.sin_pi,
    zero_smul, add_zero, neg_one_smul]

include hz hx in
/-- Genuineness gives the actual minus-one period required by the odd half-integral spectrum. -/
theorem genuine_typeBCoveredCompactPlaneRotation_two_pi
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ L V) (hg : C.IsGenuine ρ) (e : U) :
    ρ (typeACoveredCompactPlaneRotation C hp e (2 * Real.pi)) = -1 := by
  rw [typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx e]
  apply LinearMap.ext
  intro v
  exact hg v

end Langlands.RealCoveringGroups
