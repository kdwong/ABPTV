import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticShortRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootVectors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The exponential of a standard symplectic root rotation

The trigonometric coordinate rotation has the compact root generator as its
derivative at the identity, with the angle sign determined by the order of
the two positions.
-/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

private theorem hasDerivAt_matrix_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → Matrix n n ℝ) (A : Matrix n n ℝ) (x : ℝ)
    (h : ∀ i j, HasDerivAt (fun t ↦ f t i j) (A i j) x) :
    HasDerivAt f A x := by
  let L : (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hd : HasDerivAt (fun t i j ↦ f t i j) (fun i j ↦ A i j) x :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr (h i)
  exact L.hasFDerivAt.comp_hasDerivAt x hd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "SMat" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ

local instance : CompleteSpace SMat := FiniteDimensional.complete ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- The standard long-root rotation is the matrix exponential of the
difference of its two opposite standard generators.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplecticCoordinateRotation_single_eq_exp (i : ι) (t : ℝ) :
    (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i (-t))) : SMat) =
      NormedSpace.exp (t • (symplecticMatrixRootVector (.inl i) (.inr i) -
        symplecticMatrixRootVector (.inr i) (.inl i))) := by
  let angle (u : ℝ) : ι → ℝ := Pi.single i (-u)
  let r (u : ℝ) : symplecticGroup ι ℝ :=
    symplecticCoordinateRotations (Multiplicative.ofAdd (angle u))
  let f (u : ℝ) : SMat := r u
  change f t = _
  rw [symplecticMatrixRootVector_long_difference]
  have hzero : f 0 = 1 := by
    simp [f, r, angle]
  have hmul (s u : ℝ) : f (s + u) = f s * f u := by
    have ha : angle (s + u) = angle s + angle u := by
      ext j
      by_cases hij : i = j <;> simp [angle, hij, eq_comm, add_comm]
    change (r (s + u) : SMat) = (r s : SMat) * (r u : SMat)
    change (symplecticCoordinateRotations (Multiplicative.ofAdd (angle (s + u))) : SMat) = _
    rw [ha]
    exact congrArg Subtype.val (symplecticCoordinateRotations.map_mul
      (Multiplicative.ofAdd (angle s)) (Multiplicative.ofAdd (angle u)))
  refine oneParameter_algebra_eq_exp f _ hzero hmul ?_ t
  apply hasDerivAt_matrix_of_entries
  have hcos (j : ι) : HasDerivAt (fun u : ℝ ↦ Real.cos (angle u j)) 0 0 := by
    by_cases h : i = j
    · subst j
      simpa [angle, Real.cos_neg] using Real.hasDerivAt_cos 0
    · simpa [angle, Pi.single_apply, Ne.symm h] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have hsin (j : ι) : HasDerivAt (fun u : ℝ ↦ Real.sin (angle u j))
      (if i = j then -1 else 0) 0 := by
    by_cases h : i = j
    · subst j
      simpa [angle, Real.sin_neg] using (Real.hasDerivAt_sin 0).fun_neg
    · simpa [angle, Pi.single_apply, h, Ne.symm h] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  rintro (j | j) (k | k)
  all_goals
    simp only [f, r, symplecticCoordinateRotations_coe, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.zero_apply]
    by_cases hjk : j = k
    · subst k
      first
      | simpa using hcos j
      | by_cases hij : i = j <;>
          first
          | simpa [single_apply, hij] using (hsin j).fun_neg
          | simpa [single_apply, hij] using hsin j
    · have hij : ¬(i = j ∧ i = k) := by
        rintro ⟨rfl, rfl⟩
        exact hjk rfl
      simpa [diagonal_apply, single_apply, hjk, hij] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

private theorem symplecticPlaneRotation_add (s u : ℝ) :
    symplecticPlaneRotation (s + u) = symplecticPlaneRotation s * symplecticPlaneRotation u := by
  apply Subtype.ext
  change fromBlocks (sl2Rotation (s + u) : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    (sl2Rotation (s + u) : Matrix (Fin 2) (Fin 2) ℝ) =
    fromBlocks (sl2Rotation s : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      (sl2Rotation s : Matrix (Fin 2) (Fin 2) ℝ) *
    fromBlocks (sl2Rotation u : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      (sl2Rotation u : Matrix (Fin 2) (Fin 2) ℝ)
  simp [sl2Rotation_add, fromBlocks_multiply, Matrix.SpecialLinearGroup.coe_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_symplecticBlockInclusion_of_entries
    {β : Type*} [Fintype β] [DecidableEq β] (e : Fin 2 ⊕ β ≃ ι)
    (g : ℝ → symplecticGroup (Fin 2) ℝ) (Z : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (D : SMat)
    (hD : ∀ p q, D (symplecticBlockIndex e p) (symplecticBlockIndex e q) =
      fromBlocks Z 0 0 (0 : Matrix (β ⊕ β) (β ⊕ β) ℝ) p q)
    (hZ : ∀ p q, HasDerivAt (fun t : ℝ ↦ (g t : Matrix _ _ ℝ) p q) (Z p q) 0) :
    HasDerivAt (fun t : ℝ ↦ (symplecticBlockInclusion e (g t) : SMat)) D 0 := by
  apply hasDerivAt_matrix_of_entries
  intro p q
  obtain ⟨p, rfl⟩ := (symplecticBlockIndex e).surjective p
  obtain ⟨q, rfl⟩ := (symplecticBlockIndex e).surjective q
  simp only [hD, symplecticBlockInclusion_apply_index]
  cases p <;> cases q <;> first | exact hZ _ _ | exact hasDerivAt_const (0 : ℝ) _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The standard rotation for a difference root is the exponential of the
difference of its two opposite root matrices.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplecticPlaneRotation_eq_exp {β : Type*} [Fintype β] [DecidableEq β]
    (e : Fin 2 ⊕ β ≃ ι) (t : ℝ) :
    let i := e (.inl 0)
    let j := e (.inl 1)
    (symplecticBlockInclusion e (symplecticPlaneRotation t) : SMat) =
      NormedSpace.exp (t • (symplecticMatrixRootVector (.inl i) (.inl j) -
        symplecticMatrixRootVector (.inl j) (.inl i))) := by
  let i := e (.inl 0)
  let j := e (.inl 1)
  let D := symplecticMatrixRootVector (.inl i) (.inl j) -
    symplecticMatrixRootVector (.inl j) (.inl i)
  let f (u : ℝ) : SMat := symplecticBlockInclusion e (symplecticPlaneRotation u)
  change f t = NormedSpace.exp (t • D)
  refine oneParameter_algebra_eq_exp f D (by simp [f]) (fun s u ↦ ?_) ?_ t
  · simpa only [f, Submonoid.coe_mul] using
      congrArg (fun g : symplecticGroup ι ℝ ↦ (g : SMat))
        ((congrArg (symplecticBlockInclusion e) (symplecticPlaneRotation_add s u)).trans
          (map_mul _ _ _))
  · let U : Matrix (Fin 2) (Fin 2) ℝ := sl2CompactGenerator.val
    let Z := fromBlocks U 0 0 U
    have hD (p q : (Fin 2 ⊕ Fin 2) ⊕ (β ⊕ β)) :
        D (symplecticBlockIndex e p) (symplecticBlockIndex e q) =
          fromBlocks Z 0 0 (0 : Matrix (β ⊕ β) (β ⊕ β) ℝ) p q := by
      rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
        simp [D, i, j, Z, U, symplecticBlockIndex, Equiv.sumSumSumComm, Equiv.sumCongr,
          e.injective.eq_iff, Matrix.sub_apply, symplecticMatrixRootVector, sl2CompactGenerator,
          sl2E, sl2F, LieAlgebra.SpecialLinear.val_single, Matrix.single_apply]
      all_goals fin_cases p <;> fin_cases q <;> norm_num
    have hR (p q : Fin 2) : HasDerivAt
        (fun u : ℝ ↦ (sl2Rotation u : Matrix (Fin 2) (Fin 2) ℝ) p q) (U p q) 0 := by
      fin_cases p <;> fin_cases q
      · simpa [U, sl2Rotation, sl2CompactGenerator, sl2E, sl2F,
          LieAlgebra.SpecialLinear.val_single, Matrix.single] using Real.hasDerivAt_cos 0
      · simpa [U, sl2Rotation, sl2CompactGenerator, sl2E, sl2F,
          LieAlgebra.SpecialLinear.val_single, Matrix.single] using Real.hasDerivAt_sin 0
      · simpa [U, sl2Rotation, sl2CompactGenerator, sl2E, sl2F,
          LieAlgebra.SpecialLinear.val_single, Matrix.single] using (Real.hasDerivAt_sin 0).fun_neg
      · simpa [U, sl2Rotation, sl2CompactGenerator, sl2E, sl2F,
          LieAlgebra.SpecialLinear.val_single, Matrix.single] using Real.hasDerivAt_cos 0
    apply hasDerivAt_symplecticBlockInclusion_of_entries e symplecticPlaneRotation Z D hD
    rintro (p | p) (q | q) <;> first | exact hR p q | exact hasDerivAt_const (0 : ℝ) 0

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The quarter-turn conjugate of the difference-root rotation is the
exponential for the opposite of the sum root in the same coordinates.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplecticPlaneRotationPlus_eq_exp {β : Type*} [Fintype β] [DecidableEq β]
    (e : Fin 2 ⊕ β ≃ ι) (t : ℝ) :
    let i := e (.inl 0)
    let j := e (.inl 1)
    (symplecticBlockInclusion e (symplecticPlaneRotationPlus t) : SMat) =
      NormedSpace.exp (t • (symplecticMatrixRootVector (.inr i) (.inl j) -
        symplecticMatrixRootVector (.inl j) (.inr i))) := by
  let i := e (.inl 0)
  let j := e (.inl 1)
  have hij : i ≠ j := fun h ↦ by
    have he := e.injective h
    exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj he)
  let D := symplecticMatrixRootVector (.inr i) (.inl j) -
    symplecticMatrixRootVector (.inl j) (.inr i)
  let f (u : ℝ) : SMat := symplecticBlockInclusion e (symplecticPlaneRotationPlus u)
  change f t = NormedSpace.exp (t • D)
  have hmul (s u : ℝ) : symplecticPlaneRotationPlus (s + u) =
      symplecticPlaneRotationPlus s * symplecticPlaneRotationPlus u := by
    simp [symplecticPlaneRotationPlus, symplecticPlaneRotation_add, mul_assoc]
  have hzero : symplecticPlaneRotationPlus 0 = 1 := by simp [symplecticPlaneRotationPlus]
  refine oneParameter_algebra_eq_exp f D (by simp only [f, hzero, map_one, Submonoid.coe_one])
    (fun s u ↦ ?_) ?_ t
  · simpa only [f, Submonoid.coe_mul] using
      congrArg (fun g : symplecticGroup ι ℝ ↦ (g : SMat))
        ((congrArg (symplecticBlockInclusion e) (hmul s u)).trans (map_mul _ _ _))
  · let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let Z := fromBlocks 0 (-S) S 0
    have hD (p q : (Fin 2 ⊕ Fin 2) ⊕ (β ⊕ β)) :
        D (symplecticBlockIndex e p) (symplecticBlockIndex e q) =
          fromBlocks Z 0 0 (0 : Matrix (β ⊕ β) (β ⊕ β) ℝ) p q := by
      dsimp only [D]
      rw [symplecticMatrixRootVector_sum_difference i j hij]
      rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
        simp [i, j, Z, S, symplecticBlockIndex, Equiv.sumSumSumComm, Equiv.sumCongr,
          e.injective.eq_iff, Matrix.single_apply]
      all_goals fin_cases p <;> fin_cases q <;> norm_num
    apply hasDerivAt_symplecticBlockInclusion_of_entries e symplecticPlaneRotationPlus Z D hD
    rintro (p | p) (q | q)
    · simpa [Z, symplecticPlaneRotationPlus_matrix, Matrix.smul_apply] using
        (Real.hasDerivAt_cos 0).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) p q)
    · simpa only [Z, symplecticPlaneRotationPlus_matrix, fromBlocks_apply₁₂, Matrix.smul_apply,
        Matrix.neg_apply, smul_eq_mul, Real.cos_zero, neg_mul, one_mul] using
        ((Real.hasDerivAt_sin 0).fun_neg).mul_const (S p q)
    · simpa only [Z, symplecticPlaneRotationPlus_matrix, fromBlocks_apply₂₁, Matrix.smul_apply,
        smul_eq_mul, Real.cos_zero, one_mul] using
        (Real.hasDerivAt_sin 0).mul_const (S p q)
    · simpa [Z, symplecticPlaneRotationPlus_matrix, Matrix.smul_apply] using
        (Real.hasDerivAt_cos 0).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) p q)

end Langlands.RealCoveringGroups
