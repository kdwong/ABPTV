import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBGenuinePlanePeriod

/-! Anticommuting actual half-turns in the right compact double cover. -/

noncomputable section

open CliffordAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false

private theorem commonCoordinateBivectors_anticommute {A : Type*} [Ring A]
    (x y z : A) (hyy : y * y = -1)
    (hyx : y * x = -(x * y)) (hzx : z * x = -(x * z)) (hzy : z * y = -(y * z)) :
    (x * y) * (y * z) = -((y * z) * (x * y)) := by
  have hrev : (y * z) * (x * y) = x * z := by
    calc
      (y * z) * (x * y) = (y * (z * x)) * y := by noncomm_ring
      _ = (y * (-(x * z))) * y := by rw [hzx]
      _ = -(y * x) * z * y := by noncomm_ring
      _ = (x * y) * z * y := by rw [hyx]; noncomm_ring
      _ = x * (y * (z * y)) := by noncomm_ring
      _ = x * (y * (-(y * z))) := by rw [hzy]
      _ = -(x * (y * y) * z) := by noncomm_ring
      _ = x * z := by rw [hyy]; noncomm_ring
  calc
    (x * y) * (y * z) = x * (y * y) * z := by noncomm_ring
    _ = -(x * z) := by rw [hyy]; noncomm_ring
    _ = -((y * z) * (x * y)) := by rw [hrev]

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Cl" => CliffordAlgebra Q
local notation "b" => Pi.basisFun ℝ J
local notation "v" => fun i : J ↦ CliffordAlgebra.ι Q (b i)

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

include hx in
/-- The actual covered half-turn is the negative coordinate bivector in
the negative-definite Clifford realization. -/
theorem typeBCoveredCompactPlaneRotation_pi_clifford (e : U) :
    (E (typeACoveredCompactPlaneRotation C hp e Real.pi) : Cl) =
      -(v (e (.inl 0)) * v (e (.inl 1))) := by
  rw [typeACoveredCompact_rotation_clifford (-1) (Or.inr rfl) C hp E hx]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul,
    zero_add, neg_one_smul]

include hz hx in
set_option backward.isDefEq.respectTransparency false in
/-- For two coordinate planes sharing exactly their indicated middle
coordinate, their actual half-turns commute up to the covering scalar. -/
theorem typeBCoveredCompactPlaneRotation_pi_mul_pi
    (e f : U) (hshare : e (.inl 1) = f (.inl 0))
    (hne : e (.inl 0) ≠ f (.inl 1)) :
    typeACoveredCompactPlaneRotation C hp e Real.pi *
        typeACoveredCompactPlaneRotation C hp f Real.pi =
      C.z * (typeACoveredCompactPlaneRotation C hp f Real.pi *
        typeACoveredCompactPlaneRotation C hp e Real.pi) := by
  let i := e (.inl 0)
  let j := e (.inl 1)
  let k := f (.inl 1)
  have hij : i ≠ j := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (Sum.inl.inj (e.injective h))
  have hjk : j ≠ k := by
    rw [show j = f (.inl 0) from hshare]
    exact fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (f.injective h))
  have hyy : v j * v j = -1 := by
    rw [CliffordAlgebra.ι_sq_scalar, typeDCliffordCoordinate_sq]
    simp
  have halg := commonCoordinateBivectors_anticommute (v i) (v j) (v k) hyy
    (CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (typeDCliffordCoordinate_ortho (-1) j i hij.symm))
    (CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (typeDCliffordCoordinate_ortho (-1) k i hne.symm))
    (CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (typeDCliffordCoordinate_ortho (-1) k j hjk.symm))
  apply E.injective
  apply Subtype.ext
  simp only [map_mul]
  change (E (typeACoveredCompactPlaneRotation C hp e Real.pi) : Cl) *
      (E (typeACoveredCompactPlaneRotation C hp f Real.pi) : Cl) =
    (E C.z : Cl) * ((E (typeACoveredCompactPlaneRotation C hp f Real.pi) : Cl) *
      (E (typeACoveredCompactPlaneRotation C hp e Real.pi) : Cl))
  rw [typeBCoveredCompactPlaneRotation_pi_clifford C hp E hx e,
    typeBCoveredCompactPlaneRotation_pi_clifford C hp E hx f, hz, ← hshare]
  simpa only [i, j, k, neg_mul_neg, neg_one_mul] using halg

include hz hx in
/-- Every genuine representation sends the actual half-turns on adjacent
coordinate planes to anticommuting operators. -/
theorem genuine_typeBCoveredCompactPlaneRotation_pi_anticommute
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ L W) (hg : C.IsGenuine ρ)
    (e f : U) (hshare : e (.inl 1) = f (.inl 0))
    (hne : e (.inl 0) ≠ f (.inl 1)) :
    ρ (typeACoveredCompactPlaneRotation C hp e Real.pi) *
        ρ (typeACoveredCompactPlaneRotation C hp f Real.pi) =
      -(ρ (typeACoveredCompactPlaneRotation C hp f Real.pi) *
        ρ (typeACoveredCompactPlaneRotation C hp e Real.pi)) := by
  have hscalar : ρ C.z = -1 := LinearMap.ext hg
  rw [← map_mul, typeBCoveredCompactPlaneRotation_pi_mul_pi C hp E hz hx e f hshare hne,
    map_mul, hscalar, neg_one_mul, map_mul]

end Langlands.RealCoveringGroups
