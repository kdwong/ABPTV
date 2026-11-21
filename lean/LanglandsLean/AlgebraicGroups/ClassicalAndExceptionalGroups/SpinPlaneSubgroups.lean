import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.OrthogonalDiagonalGenerators
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinBivectorRotations
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinVectorAction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Module

/-!
# One-parameter subgroups in real Spin groups

Orthogonal vectors of equal norm give the circular subgroup. Orthogonal
vectors of opposite norm give the hyperbolic subgroup. Both are curves
in the original Clifford model.
-/

noncomputable section

open CliffordAlgebra

namespace Langlands.ClassicalAndExceptionalGroups

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

private theorem spinPlane_bivector_square (Q : QuadraticForm ℝ M) (a b : M)
    (ha : Q a ≠ 0) (σ : ℝ) (hb : Q b = σ * Q a) (ho : Q.IsOrtho a b) :
    ((Q a)⁻¹ • (ι Q b * ι Q a)) * ((Q a)⁻¹ • (ι Q b * ι Q a)) =
      (-σ) • (1 : CliffordAlgebra Q) := by
  have hs : (ι Q b * ι Q a) * (ι Q b * ι Q a) =
      algebraMap ℝ (CliffordAlgebra Q) (-(Q b * Q a)) := by
    calc
      _ = (ι Q b * (ι Q a * ι Q b)) * ι Q a := by simp only [mul_assoc]
      _ = -((ι Q b * ι Q b) * (ι Q a * ι Q a)) := by
        rw [ι_mul_ι_comm_of_isOrtho ho]
        simp only [mul_neg, neg_mul, mul_assoc]
      _ = _ := by rw [ι_sq_scalar, ι_sq_scalar, map_neg, map_mul]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hs, Algebra.smul_def, ← map_mul,
    ← Algebra.algebraMap_eq_smul_one]
  congr 1
  rw [hb]
  field_simp

variable (Q : QuadraticForm ℝ M)
  [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)]

private theorem exists_spinPlaneSubgroup (a b : M)
    (ha : Q a ≠ 0) (σ : ℝ) (hb : Q b = σ * Q a) (ho : Q.IsOrtho a b)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hf₀ : f 0 = 1) (hg₀ : g 0 = 0)
    (hnorm : ∀ t, f t ^ 2 + σ * g t ^ 2 = 1)
    (hfadd : ∀ s t, f (s + t) = f s * f t - σ * (g s * g t))
    (hgadd : ∀ s t, g (s + t) = f s * g t + g s * f t) :
    ∃ r : Multiplicative ℝ →* spinGroup Q,
      Continuous (fun t : ℝ ↦ r (Multiplicative.ofAdd t)) ∧
      ∀ t : ℝ, (r (Multiplicative.ofAdd t) : CliffordAlgebra Q) =
        f t • (1 : CliffordAlgebra Q) + g t • ((Q a)⁻¹ • (ι Q b * ι Q a)) := by
  let B := (Q a)⁻¹ • (ι Q b * ι Q a)
  let R (t : ℝ) : CliffordAlgebra Q := f t • 1 + g t • B
  have hB : B * B = (-σ) • (1 : CliffordAlgebra Q) :=
    spinPlane_bivector_square Q a b ha σ hb ho
  have hR (t : ℝ) : R t ∈ spinGroup Q := by
    let v : M := f t • a + g t • b
    have hs : Q.IsOrtho (f t • a) (g t • b) := by
      apply QuadraticMap.isOrtho_polarBilin.mp
      have hz : Q.polarBilin a b = 0 := QuadraticMap.isOrtho_polarBilin.mpr ho
      simp only [map_smul, LinearMap.smul_apply, hz, smul_zero]
    have hv : Q v = Q a := by
      change Q (f t • a + g t • b) = Q a
      rw [QuadraticMap.isOrtho_def.mp hs, Q.map_smul, Q.map_smul, hb]
      change (f t * f t) * Q a + (g t * g t) * (σ * Q a) = Q a
      calc
        _ = (f t ^ 2 + σ * g t ^ 2) * Q a := by ring
        _ = _ := by rw [hnorm, one_mul]
    obtain ⟨u, hu⟩ := exists_spinVectorRatio Q v a hv ha
    have he : (u : CliffordAlgebra Q) = R t := by
      rw [hu]
      change (Q a)⁻¹ • (ι Q (f t • a + g t • b) * ι Q a) = _
      calc
        _ = f t • ((Q a)⁻¹ • (ι Q a * ι Q a)) + g t • B := by
          simp only [B, map_add, map_smul, add_mul, smul_mul_assoc, smul_add]
          module
        _ = R t := by
          rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul, mul_assoc,
            inv_mul_cancel₀ ha, mul_one]
    exact he ▸ u.property
  let r : Multiplicative ℝ →* spinGroup Q :=
    { toFun := fun t ↦ ⟨R t.toAdd, hR _⟩
      map_one' := by
        apply Subtype.ext
        change R 0 = 1
        simp [R, hf₀, hg₀]
      map_mul' := fun s t ↦ by
        apply Subtype.ext
        change R (s.toAdd + t.toAdd) = R s.toAdd * R t.toAdd
        simp only [R, hfadd, hgadd, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one, hB]
        module }
  let : ContinuousAdd (CliffordAlgebra Q) := IsModuleTopology.toContinuousAdd ℝ _
  have hfC : Continuous (fun t : ℝ ↦ f t • (1 : CliffordAlgebra Q)) :=
    continuous_smul.comp (hf.prodMk (continuous_const (y := (1 : CliffordAlgebra Q))))
  have hgC : Continuous (fun t : ℝ ↦ g t • B) :=
    continuous_smul.comp (hg.prodMk (continuous_const (y := B)))
  have hc : Continuous (fun t : ℝ ↦ R t) := hfC.add hgC
  exact ⟨r, hc.subtype_mk _, fun _ ↦ rfl⟩

/-- Orthogonal vectors of equal nonzero norm determine the circular
one-parameter subgroup in the original Spin group.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem exists_spinCircularSubgroup (a b : M)
    (ha : Q a ≠ 0) (hb : Q b = Q a) (ho : Q.IsOrtho a b) :
    ∃ r : Multiplicative ℝ →* spinGroup Q,
      Continuous (fun t : ℝ ↦ r (Multiplicative.ofAdd t)) ∧
      ∀ t : ℝ, (r (Multiplicative.ofAdd t) : CliffordAlgebra Q) =
        Real.cos t • (1 : CliffordAlgebra Q) +
          Real.sin t • ((Q a)⁻¹ • (ι Q b * ι Q a)) := by
  refine exists_spinPlaneSubgroup Q a b ha 1 (by simpa using hb) ho Real.cos Real.sin
    Real.continuous_cos Real.continuous_sin Real.cos_zero Real.sin_zero ?_ ?_ ?_
  · intro t
    simpa only [one_mul, add_comm] using Real.sin_sq_add_cos_sq t
  · intro s t
    simp only [Real.cos_add, one_mul]
  · intro s t
    simp only [Real.sin_add, add_comm]

/-- Orthogonal vectors of opposite nonzero norms determine the hyperbolic
one-parameter subgroup in the original Spin group.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem exists_spinHyperbolicSubgroup (a b : M)
    (ha : Q a ≠ 0) (hb : Q b = -Q a) (ho : Q.IsOrtho a b) :
    ∃ r : Multiplicative ℝ →* spinGroup Q,
      Continuous (fun t : ℝ ↦ r (Multiplicative.ofAdd t)) ∧
      ∀ t : ℝ, (r (Multiplicative.ofAdd t) : CliffordAlgebra Q) =
        Real.cosh t • (1 : CliffordAlgebra Q) +
          Real.sinh t • ((Q a)⁻¹ • (ι Q b * ι Q a)) := by
  refine exists_spinPlaneSubgroup Q a b ha (-1) (by simpa using hb) ho Real.cosh Real.sinh
    Real.differentiable_cosh.continuous Real.differentiable_sinh.continuous
    Real.cosh_zero Real.sinh_zero ?_ ?_ ?_
  · intro t
    simpa only [neg_one_mul, sub_eq_add_neg] using Real.cosh_sq_sub_sinh_sq t
  · intro s t
    simp only [Real.cosh_add, neg_one_mul, sub_neg_eq_add]
  · intro s t
    simp only [Real.sinh_add, add_comm]

/-- The infinitesimal action of the normalized plane bivector on the
original quadratic space. -/
def spinPlaneInfinitesimal (a b : M) : Module.End ℝ M :=
  (Q a)⁻¹ • ((Q.polarBilin a).smulRight b - (Q.polarBilin b).smulRight a)

/-- The derivative at the identity of the vector action of a normalized
one-parameter spin subgroup. -/
theorem hasDerivAt_spinPlaneAction
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : QuadraticForm ℝ V) (a b : V) (r : Multiplicative ℝ →* spinGroup q)
    (f g : ℝ → ℝ) (hf₀ : f 0 = 1) (hg₀ : g 0 = 0)
    (hf : HasDerivAt f 0 0) (hg : HasDerivAt g 1 0)
    (hfe : ∀ t, f (-t) = f t) (hgo : ∀ t, g (-t) = -g t)
    (hr : ∀ t : ℝ, (r (Multiplicative.ofAdd t) : CliffordAlgebra q) =
      f t • (1 : CliffordAlgebra q) + g t • ((q a)⁻¹ • (ι q b * ι q a))) (v : V) :
    HasDerivAt (fun t : ℝ ↦ (spinVectorAction q (r (Multiplicative.ofAdd t)) :
      Module.End ℝ V) v) (spinPlaneInfinitesimal q a b v) 0 := by
  let B : CliffordAlgebra q := (q a)⁻¹ • (ι q b * ι q a)
  let P := cliffordVectorProjection q
  let Z := P (B * ι q v * B)
  let D := spinPlaneInfinitesimal q a b v
  have hB : B * ι q v - ι q v * B = ι q D := by
    change ((q a)⁻¹ • (ι q b * ι q a)) * ι q v -
      ι q v * ((q a)⁻¹ • (ι q b * ι q a)) = ι q D
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, clifford_bivector_commutator]
    simp only [D, spinPlaneInfinitesimal, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.smulRight_apply, QuadraticMap.polarBilin_apply_apply, map_smul]
  have hAct (t : ℝ) : (spinVectorAction q (r (Multiplicative.ofAdd t)) : Module.End ℝ V) v =
      (f t * f t) • v + (f t * g t) • D - (g t * g t) • Z := by
    have hneg : (r (Multiplicative.ofAdd t))⁻¹ = r (Multiplicative.ofAdd (-t)) :=
      (map_inv r (Multiplicative.ofAdd t)).symm
    have h := congrArg P (ι_spinVectorAction q (r (Multiplicative.ofAdd t)) v)
    rw [hneg, hr t, hr (-t), hfe, hgo] at h
    change P (ι q ((spinVectorAction q (r (Multiplicative.ofAdd t)) : Module.End ℝ V) v)) =
      P ((f t • 1 + g t • B) * ι q v * (f t • 1 + (-g t) • B)) at h
    have hmul : (f t • 1 + g t • B) * ι q v * (f t • 1 + (-g t) • B) =
        (f t * f t) • ι q v + (f t * g t) • (B * ι q v - ι q v * B) -
          (g t * g t) • (B * ι q v * B) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [hmul, hB, map_sub, map_add, map_smul, map_smul, map_smul] at h
    simpa only [P, Z, cliffordVectorProjection_ι] using h
  have h₁ := (hf.mul hf).smul_const v
  have h₂ := (hf.mul hg).smul_const D
  have h₃ := (hg.mul hg).smul_const Z
  have hder := (h₁.add h₂).sub h₃
  have heq : (fun t : ℝ ↦ (f t * f t) • v + (f t * g t) • D - (g t * g t) • Z) =
      (fun t : ℝ ↦ (spinVectorAction q (r (Multiplicative.ofAdd t)) : Module.End ℝ V) v) :=
    funext fun t ↦ (hAct t).symm
  have h' := hder.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm)
  simpa only [hf₀, hg₀, zero_mul, mul_zero, one_mul, add_zero, zero_add, smul_zero,
    zero_smul, one_smul, sub_zero] using h'

/-- For an orthogonal pair of equal or opposite nonzero norms, an actual
Spin one-parameter subgroup has the prescribed infinitesimal action on
the original quadratic space.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem exists_spinPlaneSubgroup_with_action_derivative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : QuadraticForm ℝ V)
    [TopologicalSpace (CliffordAlgebra q)] [IsModuleTopology ℝ (CliffordAlgebra q)]
    (a b : V) (ha : q a ≠ 0) (hb : q b = q a ∨ q b = -q a) (ho : q.IsOrtho a b) :
    ∃ r : Multiplicative ℝ →* spinGroup q,
      Continuous (fun t : ℝ ↦ r (Multiplicative.ofAdd t)) ∧
      ∀ v : V, HasDerivAt (fun t : ℝ ↦ (spinVectorAction q (r (Multiplicative.ofAdd t)) :
        Module.End ℝ V) v) (spinPlaneInfinitesimal q a b v) 0 := by
  rcases hb with hb | hb
  · obtain ⟨r, hc, hr⟩ := exists_spinCircularSubgroup q a b ha hb ho
    exact ⟨r, hc, hasDerivAt_spinPlaneAction q a b r Real.cos Real.sin Real.cos_zero Real.sin_zero
      (by simpa using Real.hasDerivAt_cos 0) (by simpa using Real.hasDerivAt_sin 0)
      Real.cos_neg Real.sin_neg hr⟩
  · obtain ⟨r, hc, hr⟩ := exists_spinHyperbolicSubgroup q a b ha hb ho
    exact ⟨r, hc, hasDerivAt_spinPlaneAction q a b r Real.cosh Real.sinh
      Real.cosh_zero Real.sinh_zero
      (by simpa using Real.hasDerivAt_cosh 0) (by simpa using Real.hasDerivAt_sinh 0)
      Real.cosh_neg Real.sinh_neg hr⟩

section DiagonalCoordinates

open scoped Matrix

variable {I : Type*} [Fintype I]

/-- The polarization of the real diagonal form in its original coordinates.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem polar_weightedSumSquares_real (s x y : I → ℝ) :
    QuadraticMap.polar (QuadraticMap.weightedSumSquares ℝ s : (I → ℝ) → ℝ) x y =
      ∑ i, 2 * s i * x i * y i := by
  simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Pi.add_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [DecidableEq I]

private theorem weightedSumSquares_single_real (s : I → ℝ) (i : I) :
    QuadraticMap.weightedSumSquares ℝ s (Pi.single i 1) = s i := by
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.single_apply, smul_eq_mul]
  simp only [apply_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem polar_weightedSumSquares_single_real (s : I → ℝ) (i : I) (v : I → ℝ) :
    QuadraticMap.polar (QuadraticMap.weightedSumSquares ℝ s : (I → ℝ) → ℝ)
      (Pi.single i 1) v = 2 * s i * v i := by
  rw [polar_weightedSumSquares_real]
  simp only [Pi.single_apply, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The infinitesimal Spin action on a coordinate plane is twice the
corresponding skew-adjoint matrix generator.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem spinPlaneInfinitesimal_weightedSumSquares (s : I → ℝ) (i j : I) (hi : s i ≠ 0) :
    spinPlaneInfinitesimal (QuadraticMap.weightedSumSquares ℝ s) (Pi.single i 1) (Pi.single j 1) =
      (2 : ℝ) • (orthogonalDiagonalGenerator s i j).mulVecLin := by
  apply LinearMap.ext
  intro v
  simp only [spinPlaneInfinitesimal, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smulRight_apply, QuadraticMap.polarBilin_apply_apply,
    weightedSumSquares_single_real, polar_weightedSumSquares_single_real,
    orthogonalDiagonalGenerator, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.single_mulVec_eq, one_mul]
  have hleft : (s i)⁻¹ * (2 * s i * v i) = 2 * v i := by
    field_simp
  have hright : (s i)⁻¹ * (2 * s j * v j) = 2 * (s j / s i * v j) := by ring
  simp only [smul_sub, smul_smul, hleft, hright]

/-- The elementary generator on distinct coordinates of equal or opposite
weights is obtained from an actual Clifford Spin one-parameter subgroup.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem exists_spinCoordinateSubgroup_with_action_derivative (s : I → ℝ)
    [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ s))]
    [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ s))]
    (i j : I) (hij : i ≠ j) (hi : s i ≠ 0) (hj : s j = s i ∨ s j = -s i) :
    let q := QuadraticMap.weightedSumSquares ℝ s
    ∃ r : Multiplicative ℝ →* spinGroup q,
      Continuous (fun t : ℝ ↦ r (Multiplicative.ofAdd t)) ∧
      ∀ v : I → ℝ, HasDerivAt (fun t : ℝ ↦ (spinVectorAction q (r (Multiplicative.ofAdd t)) :
        Module.End ℝ (I → ℝ)) v) ((2 : ℝ) • (orthogonalDiagonalGenerator s i j).mulVecLin v) 0 := by
  let q := QuadraticMap.weightedSumSquares ℝ s
  have ha : q (Pi.single i 1) ≠ 0 := by simpa only [q, weightedSumSquares_single_real] using hi
  have hb : q (Pi.single j 1) = q (Pi.single i 1) ∨
      q (Pi.single j 1) = -q (Pi.single i 1) := by
    simpa only [q, weightedSumSquares_single_real] using hj
  have ho : q.IsOrtho (Pi.single i 1) (Pi.single j 1) := by
    apply QuadraticMap.isOrtho_polarBilin.mp
    simp [q, QuadraticMap.polarBilin_apply_apply, polar_weightedSumSquares_single_real, hij]
  obtain ⟨r, hc, hr⟩ := exists_spinPlaneSubgroup_with_action_derivative q _ _ ha hb ho
  refine ⟨r, hc, fun v ↦ ?_⟩
  simpa only [q, spinPlaneInfinitesimal_weightedSumSquares s i j hi, LinearMap.smul_apply]
    using hr v

end DiagonalCoordinates

end Langlands.ClassicalAndExceptionalGroups
