import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Lie.OfAssociative
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCorootTracePositivity
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Tower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.BorelMatrixOrbit

/-!
# The trace form and the zero adjoint weight of a split torus

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

noncomputable section

open scoped Matrix

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ

/-- The trace pairing on a real matrix Lie representation. -/
def matrixTracePairing (ρ : L →ₗ⁅ℝ⁆ M) : LinearMap.BilinForm ℝ L where
  toFun x :=
    { toFun y := (ρ x * ρ y).trace
      map_add' y z := by rw [map_add, mul_add, Matrix.trace_add]
      map_smul' r y := by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul]; rfl }
  map_add' x y := by
    ext z
    change (ρ (x + y) * ρ z).trace = (ρ x * ρ z).trace + (ρ y * ρ z).trace
    rw [map_add, add_mul, Matrix.trace_add]
  map_smul' r x := by
    ext z
    change (ρ (r • x) * ρ z).trace = r • (ρ x * ρ z).trace
    rw [map_smul, Matrix.smul_mul, Matrix.trace_smul]

theorem matrixTracePairing_isSymm (ρ : L →ₗ⁅ℝ⁆ M) :
    (matrixTracePairing ρ).IsSymm := ⟨fun x y ↦ by
      change (ρ x * ρ y).trace = (ρ y * ρ x).trace
      exact Matrix.trace_mul_comm _ _⟩

/-- The negative trace pairing with the involution is positive in a
faithful matrix representation in which the involution is negative transpose. -/
theorem matrixTracePairing_neg_apply_pos_of_negativeTranspose
    (ρ : L →ₗ⁅ℝ⁆ M) (hρ : Function.Injective ρ) (τ : L → L)
    (hτ : ∀ x, ρ (τ x) = -(ρ x)ᵀ) (x : L) (hx : x ≠ 0) :
    0 < -matrixTracePairing ρ (τ x) x := by
  rw [(matrixTracePairing_isSymm ρ).eq (τ x) x]
  change 0 < -(ρ x * ρ (τ x)).trace
  rw [hτ, mul_neg, Matrix.trace_neg, neg_neg]
  exact matrix_trace_mul_transpose_pos (ρ x) (fun h ↦ hx (hρ (h.trans ρ.map_zero.symm)))

/-- A positive Gram matrix gives the same trace positivity as the identity
matrix, since trace is invariant under change of basis. -/
theorem matrixTracePairing_neg_apply_pos_of_gram
    (ρ : L →ₗ⁅ℝ⁆ M) (hρ : Function.Injective ρ) (τ : L → L)
    (S : Mˣ) (hgram : ∀ x, (ρ (τ x))ᵀ * ((S : M)ᵀ * (S : M)) +
      ((S : M)ᵀ * (S : M)) * ρ x = 0)
    (x : L) (hx : x ≠ 0) : 0 < -matrixTracePairing ρ (τ x) x := by
  let A : M := (S : M) * ρ x * (↑S⁻¹ : M)
  let B : M := (S : M) * ρ (τ x) * (↑S⁻¹ : M)
  have hT₁ : (↑S⁻¹ : M)ᵀ * (S : M)ᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose S.mul_inv
  have hT₂ : (S : M)ᵀ * (↑S⁻¹ : M)ᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose S.inv_mul
  have h : Bᵀ + A = 0 := by
    have he := congrArg (fun Z : M ↦ (↑S⁻¹ : M)ᵀ * Z * (↑S⁻¹ : M)) (hgram x)
    simpa only [A, B, Matrix.transpose_mul, mul_add, add_mul, zero_mul, mul_zero, mul_assoc,
      ← mul_assoc ((S : M)ᵀ) (↑S⁻¹ : M)ᵀ, hT₂, one_mul,
      ← mul_assoc (↑S⁻¹ : M)ᵀ (S : M)ᵀ, hT₁, Units.mul_inv, mul_one] using he
  have hB : B = -Aᵀ := by
    have ht := congrArg Matrix.transpose (eq_neg_of_add_eq_zero_left h)
    simpa only [Matrix.transpose_neg, Matrix.transpose_transpose] using ht
  have hA : A ≠ 0 := by
    intro h
    have he := congrArg (fun Z : M ↦ (↑S⁻¹ : M) * Z * (S : M)) h
    have hz : ρ x = 0 := by
      simpa [A, mul_assoc, ← mul_assoc (↑S⁻¹ : M) (S : M)] using he
    exact hx (hρ (hz.trans ρ.map_zero.symm))
  rw [(matrixTracePairing_isSymm ρ).eq (τ x) x]
  change 0 < -(ρ x * ρ (τ x)).trace
  have htrace : (A * B).trace = (ρ x * ρ (τ x)).trace := by
    rw [show A * B = (S : M) * (ρ x * ρ (τ x)) * (↑S⁻¹ : M) by
      simp only [A, B, mul_assoc]
      rw [← mul_assoc (↑S⁻¹ : M) (S : M), Units.inv_mul, one_mul],
      Matrix.trace_units_conj]
  rw [← htrace, hB, mul_neg, Matrix.trace_neg, neg_neg]
  exact matrix_trace_mul_transpose_pos A hA

/-- In a faithful realization of the Cartan involution by negative
transpose, the matrix trace pairing is nondegenerate. -/
theorem matrixTracePairing_nondegenerate_of_negativeTranspose
    (ρ : L →ₗ⁅ℝ⁆ M) (hρ : Function.Injective ρ) (τ : L → L)
    (hτ : ∀ x, ρ (τ x) = -(ρ x)ᵀ) :
    (matrixTracePairing ρ).Nondegenerate := by
  have h (x : L) (hx : ∀ y, matrixTracePairing ρ x y = 0) : x = 0 := by
    by_contra hne
    have hx' : ρ x ≠ 0 := fun hz ↦ hne (hρ (hz.trans ρ.map_zero.symm))
    have hz := hx (τ x)
    change (ρ x * ρ (τ x)).trace = 0 at hz
    rw [hτ, mul_neg, Matrix.trace_neg, neg_eq_zero] at hz
    exact (matrix_trace_mul_transpose_pos (ρ x) hx').ne' hz
  exact ⟨h, fun x hx ↦ h x (fun y ↦ (matrixTracePairing_isSymm ρ).eq x y |>.trans (hx y))⟩

/-- Every adjoint operator is skew-adjoint for the matrix trace pairing. -/
theorem matrixTracePairing_lie_skewAdjoint
    (ρ : L →ₗ⁅ℝ⁆ M) (h x y : L) :
    matrixTracePairing ρ ⁅h, x⁆ y = -matrixTracePairing ρ x ⁅h, y⁆ := by
  change (ρ ⁅h, x⁆ * ρ y).trace = -(ρ x * ρ ⁅h, y⁆).trace
  simp only [LieHom.map_lie, Ring.lie_def, sub_mul, mul_sub, Matrix.trace_sub]
  simp only [mul_assoc]
  have hcyc : (ρ h * (ρ x * ρ y)).trace = (ρ x * (ρ y * ρ h)).trace :=
    (Matrix.trace_mul_cycle' (ρ h) (ρ x) (ρ y)).trans
      (Matrix.trace_mul_cycle' (ρ y) (ρ h) (ρ x))
  rw [hcyc]
  ring

open scoped TensorProduct in
/-- The scalar extension of the real trace pairing is the trace pairing
of the complexified matrix representation. -/
theorem matrixTracePairing_baseChange_apply (ρ : L →ₗ⁅ℝ⁆ M) (x y : ℂ ⊗[ℝ] L) :
    (matrixTracePairing ρ).baseChange ℂ x y =
      (complexifiedLieMatrix ρ x * complexifiedLieMatrix ρ y).trace := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz =>
    rw [map_add, LinearMap.add_apply, hx, hz, map_add, add_mul, Matrix.trace_add]
  | tmul c x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz =>
      rw [map_add, hy, hz, map_add, mul_add, Matrix.trace_add]
    | tmul d y =>
      rw [LinearMap.BilinForm.baseChange_tmul, complexifiedLieMatrix_tmul,
        complexifiedLieMatrix_tmul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_smul, ← (algebraMap ℝ ℂ).mapMatrix.map_mul]
      change (matrixTracePairing ρ x y) • (c * d) =
        (c * d) * Matrix.trace ((ρ x * ρ y).map (algebraMap ℝ ℂ))
      rw [← AddMonoidHom.map_trace (algebraMap ℝ ℂ), Algebra.smul_def, mul_comm]
      rfl

open scoped TensorProduct in
/-- The scalar extension of the matrix trace pairing is symmetric. -/
theorem matrixTracePairing_baseChange_isSymm (ρ : L →ₗ⁅ℝ⁆ M) :
    ((matrixTracePairing ρ).baseChange ℂ).IsSymm :=
  ⟨fun x y ↦ by
    rw [matrixTracePairing_baseChange_apply, matrixTracePairing_baseChange_apply, Matrix.trace_mul_comm]⟩

open scoped TensorProduct in
/-- The complexified trace pairing is invariant under the adjoint action. -/
theorem matrixTracePairing_baseChange_lie_skewAdjoint (ρ : L →ₗ⁅ℝ⁆ M)
    (h x y : ℂ ⊗[ℝ] L) :
    (matrixTracePairing ρ).baseChange ℂ ⁅h, x⁆ y =
      -(matrixTracePairing ρ).baseChange ℂ x ⁅h, y⁆ := by
  let D := complexifiedLieMatrix ρ
  rw [matrixTracePairing_baseChange_apply, matrixTracePairing_baseChange_apply,
    D.map_lie, D.map_lie]
  simp only [Ring.lie_def, sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  have hc := (Matrix.trace_mul_cycle' (D h) (D x) (D y)).trans
    (Matrix.trace_mul_cycle' (D y) (D h) (D x))
  rw [hc]
  ring

open scoped TensorProduct in
/-- Matrix conjugation preserves the scalar extension of the trace form. -/
theorem matrixTracePairing_baseChange_conj
    (ρ : L →ₗ⁅ℝ⁆ M) (e : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (he : ∀ x, complexifiedLieMatrix ρ (e x) =
      (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * complexifiedLieMatrix ρ x * u.val)
    (x y : ℂ ⊗[ℝ] L) :
    (matrixTracePairing ρ).baseChange ℂ (e x) (e y) =
      (matrixTracePairing ρ).baseChange ℂ x y := by
  rw [matrixTracePairing_baseChange_apply, matrixTracePairing_baseChange_apply, he, he,
    show (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * complexifiedLieMatrix ρ x * u.val *
        ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * complexifiedLieMatrix ρ y * u.val) =
      (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) *
        (complexifiedLieMatrix ρ x * complexifiedLieMatrix ρ y) * u.val by
      simp only [mul_assoc]
      rw [← mul_assoc (u : Matrix (Fin n) (Fin n) ℂ) (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ),
        Units.mul_inv, one_mul]]
  exact Matrix.trace_units_conj' u _

/-- The trace of the square of a nonzero real diagonalizable matrix
is positive. -/
theorem matrix_trace_square_pos_of_conj_diagonal
    (A : M) (hA : A ≠ 0) (P : Mˣ) (w : Fin n → ℝ)
    (hw : A = (P : M) * Matrix.diagonal w * ((P⁻¹ : Mˣ) : M)) :
    0 < (A * A).trace := by
  let D := Matrix.diagonal w
  have hP : ((P⁻¹ : Mˣ) : M) * (P : M) = 1 := Units.inv_mul P
  have hD : A * A = (P : M) * (D * D) * ((P⁻¹ : Mˣ) : M) := by
    rw [hw]
    simp only [← mul_assoc, D]
    rw [mul_assoc ((P : M) * Matrix.diagonal w), hP, mul_one, mul_assoc (P : M)]
  have ht : (A * A).trace = (D * D).trace := by
    rw [hD, Matrix.trace_mul_comm, ← mul_assoc, hP, one_mul]
  have hne : ∃ i, w i ≠ 0 := by
    by_contra! h
    apply hA
    rw [hw, show w = (fun _ ↦ 0) from funext h, Matrix.diagonal_zero, mul_zero, zero_mul]
  obtain ⟨i, hi⟩ := hne
  rw [ht]
  change 0 < (Matrix.diagonal w * Matrix.diagonal w).trace
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  exact (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (w j))).mpr
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- The trace pairing vanishes on a pair of adjoint weight spaces whose
weights have nonzero sum. -/
theorem matrixTracePairing_apply_eq_zero_of_mem_weightSpace
    (ρ : L →ₗ⁅ℝ⁆ M) (a : LieSubalgebra ℝ L)
    {f g : a → ℝ} {x y : L} (hx : x ∈ LieModule.weightSpace L f)
    (hy : y ∈ LieModule.weightSpace L g) (hfg : f + g ≠ 0) :
    matrixTracePairing ρ x y = 0 := by
  obtain ⟨h, hh⟩ : ∃ h : a, f h + g h ≠ 0 := by
    by_contra! hall
    exact hfg (funext hall)
  have hx' : ⁅(h : L), x⁆ = f h • x := (LieModule.mem_weightSpace _ _).mp hx h
  have hy' : ⁅(h : L), y⁆ = g h • y := (LieModule.mem_weightSpace _ _).mp hy h
  have he := matrixTracePairing_lie_skewAdjoint ρ (h : L) x y
  rw [hx', hy', map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at he
  apply (mul_eq_zero.mp (_ : (f h + g h) * matrixTracePairing ρ x y = 0)).resolve_left hh
  rw [add_mul, he, neg_add_cancel]

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open LieAlgebra LieModule
open scoped Matrix

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- A weight decomposition for an abelian subalgebra gives a
nondegenerate trace pairing on its zero weight space, provided
the ambient trace pairing is nondegenerate. -/
theorem matrixTracePairing_restrict_zeroWeight_nondegenerate
    {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (ρ : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (hρ : (matrixTracePairing ρ).Nondegenerate)
    (a : LieSubalgebra ℝ L) (χ : ι → a → ℝ)
    (hspan : ⨆ i, (weightSpace L (χ i)).toSubmodule = ⊤) :
    ((matrixTracePairing ρ).restrict (weightSpace L (0 : a → ℝ)).toSubmodule).Nondegenerate := by
  let Q := matrixTracePairing ρ
  let Z := (weightSpace L (0 : a → ℝ)).toSubmodule
  let W (i : ι) := (weightSpace L (χ i)).toSubmodule
  have hright (x : Z) (hx : ∀ y : Z, Q (y : L) (x : L) = 0) : x = 0 := by
    apply Subtype.ext
    apply hρ.2
    intro y
    have hy : y ∈ ⨆ i, W i := hspan.symm ▸ Submodule.mem_top
    refine Submodule.iSup_induction W (motive := fun v ↦ Q v (x : L) = 0) hy ?_ ?_ ?_
    · intro i v hv
      by_cases hz : χ i = 0
      · apply hx ⟨v, ?_⟩
        change v ∈ (weightSpace L (0 : a → ℝ)).toSubmodule
        rw [← hz]
        exact hv
      · obtain ⟨h, hh⟩ : ∃ h : a, χ i h ≠ 0 := by
          by_contra! hn
          exact hz (funext hn)
        have h1 : ⁅(h : L), v⁆ = χ i h • v :=
          (mem_weightSpace _ _).mp hv h
        have h2 : ⁅(h : L), (x : L)⁆ = 0 := by
          have he := (mem_weightSpace _ _).mp x.property h
          change ⁅(h : L), (x : L)⁆ = (0 : a → ℝ) h • (x : L) at he
          simpa only [Pi.zero_apply, zero_smul] using he
        have he := matrixTracePairing_lie_skewAdjoint ρ (h : L) v (x : L)
        change Q ⁅(h : L), v⁆ (x : L) = - Q v ⁅(h : L), (x : L)⁆ at he
        rw [h1, h2, map_zero, neg_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at he
        exact (mul_eq_zero.mp he).resolve_left hh
    · simp
    · intro v w hv hw
      rw [map_add, LinearMap.add_apply, hv, hw, add_zero]
  exact ⟨fun x hx ↦ hright x (fun y ↦ (matrixTracePairing_isSymm ρ).eq _ _ |>.trans (hx y)), hright⟩

end Langlands.RealCoveringGroups

end
end


section

namespace Langlands.RealCoveringGroups

open LinearMap

/-- The kernel of an operator skew-adjoint for a nondegenerate bilinear
form inherits a nondegenerate restriction when the kernel and image
are complementary. -/
theorem nondegenerate_restrict_ker_of_skewAdjoint
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : LinearMap.BilinForm K V) (hQ : Q.Nondegenerate) (A : V →ₗ[K] V)
    (hskew : ∀ x y, Q (A x) y = -Q x (A y))
    (hcompl : IsCompl A.ker A.range) :
    (Q.restrict A.ker).Nondegenerate := by
  constructor
  · intro x hx
    apply Subtype.ext
    apply hQ.1
    intro y
    have hy : y ∈ A.ker ⊔ A.range := hcompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, v, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    have hx0 : A x = 0 := x.property
    have hzero : Q (x : V) u = 0 := hx ⟨u, hu⟩
    rw [map_add, hzero, zero_add]
    have h := hskew x w
    rw [hx0, map_zero, LinearMap.zero_apply, zero_eq_neg] at h
    exact h
  · intro x hx
    apply Subtype.ext
    apply hQ.2
    intro y
    have hy : y ∈ A.ker ⊔ A.range := hcompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, v, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    have hx0 : A x = 0 := x.property
    have hzero : Q u (x : V) = 0 := hx ⟨u, hu⟩
    rw [map_add, LinearMap.add_apply, hzero, zero_add, hskew w x, hx0, map_zero, neg_zero]

/-- If a proper subspace and the containing subspace both have nondegenerate
restrictions of a symmetric bilinear form in characteristic zero, there
is a nonisotropic vector in the containing subspace orthogonal to the
proper subspace. -/
theorem exists_nonisotropic_mem_orthogonal_of_lt
    {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (Q : LinearMap.BilinForm K V) (hQ : Q.IsSymm) (A Z : Submodule K V) (hle : A < Z)
    (hA : (Q.restrict A).Nondegenerate) (hZ : (Q.restrict Z).Nondegenerate) :
    ∃ x ∈ Z, x ∈ Q.orthogonal A ∧ Q x x ≠ 0 := by
  have hcompl := Q.isCompl_orthogonal_of_restrict_nondegenerate hQ.isRefl hA
  have hdecomp (y : V) (hy : y ∈ Z) :
      ∃ a ∈ A, ∃ w ∈ Z ⊓ Q.orthogonal A, a + w = y := by
    have hy' : y ∈ A ⊔ Q.orthogonal A := hcompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hy'
    have hwZ : w ∈ Z := by
      have hd := Z.sub_mem hy (hle.le ha)
      rwa [add_sub_cancel_left] at hd
    exact ⟨a, ha, w, ⟨hwZ, hw⟩, rfl⟩
  obtain ⟨y, hy, hya⟩ := SetLike.exists_of_lt hle
  obtain ⟨a, ha, u, hu, rfl⟩ := hdecomp y hy
  have hune : u ≠ 0 := fun h ↦ hya (by simpa only [h, add_zero] using ha)
  by_contra! h
  have hpair (v w : V) (hv : v ∈ Z ⊓ Q.orthogonal A) (hw : w ∈ Z ⊓ Q.orthogonal A) :
      Q v w = 0 := by
    have hsum := h (v + w) (Z.add_mem hv.1 hw.1) ((Q.orthogonal A).add_mem hv.2 hw.2)
    have hz : Q v w + Q v w = 0 := by
      simpa only [map_add, LinearMap.add_apply, h v hv.1 hv.2, h w hw.1 hw.2,
        hQ.eq w v, zero_add, add_zero] using hsum
    rw [← two_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
  apply hune
  have hzero : (⟨u, hu.1⟩ : Z) = 0 := hZ.2 _ (by
    rintro ⟨v, hv⟩
    obtain ⟨b, hb, w, hw, rfl⟩ := hdecomp v hv
    change Q (b + w) u = 0
    rw [map_add, LinearMap.add_apply, hu.2 b hb, hpair w u hw hu, add_zero])
  exact congrArg Subtype.val hzero

end Langlands.RealCoveringGroups

end


section

noncomputable section

open Polynomial Module.End
open scoped Matrix

namespace Langlands.RealCoveringGroups

variable {n : ℕ}
local notation "MR" => Matrix (Fin n) (Fin n) ℝ
local notation "MC" => Matrix (Fin n) (Fin n) ℂ

set_option backward.isDefEq.respectTransparency false in
/-- A semisimple real matrix stays semisimple after extension of
its coefficients to the complex field. -/
theorem isSemisimple_toLin_complex_of_isSemisimple_real
    (S : MR) (hS : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' S)) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((Algebra.ofId ℝ ℂ).mapMatrix S : MC)) := by
  let eR : MR ≃ₐ[ℝ] Module.End ℝ (Fin n → ℝ) := Matrix.toLinAlgEquiv'
  let eC : MC ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
  let f : MR →ₐ[ℝ] MC := (Algebra.ofId ℝ ℂ).mapMatrix
  let p := minpoly ℝ (eR S)
  have hp : p.Separable := PerfectField.separable_iff_squarefree.mpr hS.minpoly_squarefree
  have hzero : aeval S p = 0 := by
    apply eR.injective
    rw [← aeval_algHom_apply, map_zero]
    exact minpoly.aeval ℝ (eR S)
  have hzero' : aeval (f S) p = 0 := by
    rw [aeval_algHom_apply, hzero, map_zero]
  have hzero'' : aeval (f S) (p.map (algebraMap ℝ ℂ)) = 0 := by
    rw [aeval_map_algebraMap, hzero']
  apply isSemisimple_of_squarefree_aeval_eq_zero hp.map.squarefree
  change aeval (eC (f S)) (p.map (algebraMap ℝ ℂ)) = 0
  rw [aeval_algHom_apply, hzero'', map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- A real matrix has commuting real nilpotent and semisimple parts,
both polynomial in the original matrix. -/
theorem exists_nilpotent_semisimple_realMatrix (X : MR) :
    ∃ N S : MR, X = N + S ∧ IsNilpotent N ∧
      Module.End.IsSemisimple (Matrix.toLinAlgEquiv' S) ∧
      N ∈ Algebra.adjoin ℝ {X} ∧ S ∈ Algebra.adjoin ℝ {X} := by
  let e : MR ≃ₐ[ℝ] Module.End ℝ (Fin n → ℝ) := Matrix.toLinAlgEquiv'
  obtain ⟨N', hN', S', hS', hN, hS, he⟩ := (e X).exists_isNilpotent_isSemisimple
  refine ⟨e.symm N', e.symm S', ?_, hN.map e.symm.toRingHom, ?_, ?_, ?_⟩
  · apply e.injective
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
    exact he
  · change (e (e.symm S')).IsSemisimple
    rw [e.apply_symm_apply]
    exact hS
  · rw [Algebra.adjoin_singleton_eq_range_aeval] at hN' ⊢
    obtain ⟨q, hq⟩ := hN'
    refine ⟨q, e.injective ?_⟩
    change e (aeval X q) = _
    rw [← aeval_algHom_apply, e.apply_symm_apply]
    exact hq
  · rw [Algebra.adjoin_singleton_eq_range_aeval] at hS' ⊢
    obtain ⟨q, hq⟩ := hS'
    refine ⟨q, e.injective ?_⟩
    change e (aeval X q) = _
    rw [← aeval_algHom_apply, e.apply_symm_apply]
    exact hq

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open LieAlgebra LieModule
open scoped Matrix

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The zero weight space of the original split torus equals its
differential image if the semisimple parts of the matrices in the
zero weight space belong to that differential image. -/
theorem zeroWeight_eq_of_semisimplePart_mem
    (ρ : L →ₗ⁅ℝ⁆ M) (hρ : (matrixTracePairing ρ).Nondegenerate)
    (a : LieSubalgebra ℝ L) [IsLieAbelian a]
    (hA : ∀ x : a, (x : L) ≠ 0 → 0 < matrixTracePairing ρ x x)
    (χ : ι → a → ℝ)
    (hspan : ⨆ i, (weightSpace L (χ i)).toSubmodule = ⊤)
    (hS : ∀ x ∈ weightSpace L (0 : a → ℝ), ∀ N S : M,
      ρ x = N + S → IsNilpotent N →
      Module.End.IsSemisimple (Matrix.toLinAlgEquiv' S) →
      N ∈ Algebra.adjoin ℝ {ρ x} → S ∈ Algebra.adjoin ℝ {ρ x} →
      S ∈ a.toSubmodule.map ρ.toLinearMap) :
    (weightSpace L (0 : a → ℝ)).toSubmodule = a.toSubmodule := by
  let Z := (weightSpace L (0 : a → ℝ)).toSubmodule
  let Q := matrixTracePairing ρ
  have hle : a.toSubmodule ≤ Z := by
    intro x hx
    apply (mem_weightSpace _ _).mpr
    intro y
    change ⁅(y : L), x⁆ = (0 : a → ℝ) y • x
    rw [Pi.zero_apply, zero_smul]
    exact congrArg Subtype.val (trivial_lie_zero a a y ⟨x, hx⟩)
  by_contra hne
  have hlt : a.toSubmodule < Z := lt_of_le_of_ne hle (Ne.symm hne)
  have hZA : (Q.restrict Z).Nondegenerate :=
    matrixTracePairing_restrict_zeroWeight_nondegenerate ρ hρ a χ hspan
  have hAa : (Q.restrict a.toSubmodule).Nondegenerate := by
    have h (x : a.toSubmodule) (hx : (Q.restrict a.toSubmodule) x x = 0) : x = 0 := by
      apply Subtype.ext
      by_contra he
      exact (hA ⟨x, x.property⟩ he).ne' hx
    exact ⟨fun x hx ↦ h x (hx x), fun x hx ↦ h x (hx x)⟩
  obtain ⟨x, hx, hxo, hxx⟩ :=
    exists_nonisotropic_mem_orthogonal_of_lt Q (matrixTracePairing_isSymm ρ) a.toSubmodule Z
      hlt hAa hZA
  obtain ⟨N, S, hsum, hN, hs, hnAdj, hsAdj⟩ := exists_nilpotent_semisimple_realMatrix (ρ x)
  obtain ⟨y, hy, hyS⟩ := hS x hx N S hsum hN hs hnAdj hsAdj
  have h₁ : (ρ x * N).trace = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent
      ((Algebra.commute_of_mem_adjoin_self hnAdj).isNilpotent_mul_left hN)).eq_zero
  have h₂ : (ρ x * S).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    change ρ y = S at hyS
    rw [← hyS]
    exact hxo y hy
  apply hxx
  change (ρ x * ρ x).trace = 0
  calc
    _ = (ρ x * (N + S)).trace := congrArg (fun u : M ↦ (ρ x * u).trace) hsum
    _ = 0 := by rw [mul_add, Matrix.trace_add, h₁, h₂, add_zero]

end Langlands.RealCoveringGroups

end
end

