import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixDeterminantCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Ring.Idempotent

/-! # Determinants of restricted real matrix representations -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule Matrix
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the real determinant along a real matrix curve
through the identity is the trace of the derivative of the curve.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem hasDerivAt_realMatrix_det_of_one
    (f : ℝ → Matrix n n ℝ) (A : Matrix n n ℝ)
    (h0 : f 0 = 1) (hf : HasDerivAt f A 0) :
    HasDerivAt (fun t ↦ (f t).det) (Matrix.trace A) 0 := by
  have hd := hasFDerivAt_det_one_of_rclike (n := n) (𝕜 := ℝ)
  rw [← h0] at hd
  exact hd.comp_hasDerivAt 0 hf

local notation "R" => CommRingCat.of ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- An affine matrix expression in an algebraic representation has a
regular determinant.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_evaluation_affine_matrix_det_sub_one
    (G : Scheme) [G.Over (Spec R)] [GrpObj (G.asOver (Spec R))] {n : ℕ}
    (f : Grp.mk (G.asOver (Spec R)) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
    (C P : Matrix (Fin n) (Fin n) ℝ) :
    ∃ b : Γ(G, ⊤), ∀ g : points ℝ G ℝ, realPointsEvaluation G g b =
      (C + P * (generalLinearRealPointHom G n f g : Matrix (Fin n) (Fin n) ℝ)).det - 1 := by
  choose a ha using exists_evaluation_generalLinearRealPointHom_entry G n f
  let A : Matrix (Fin n) (Fin n) Γ(G, ⊤) := Matrix.of a
  let c : ℝ →+* Γ(G, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ (G ↘ Spec R).appTop).hom
  let ev (p : points ℝ G ℝ) : Γ(G, ⊤) →+* ℝ :=
    (Scheme.ΓSpecIso R).hom.hom.comp p.left.appTop.hom
  have hc (p : points ℝ G ℝ) (r : ℝ) : ev p (c r) = r := by
    have hp : p.left ≫ (G ↘ Spec R) = 𝟙 (Spec R) := by
      rw [show G ↘ Spec R = (G.asOver (Spec R)).hom from rfl, Over.w p]
      simp [specOver]
    have h : (G ↘ Spec R).appTop ≫ p.left.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, hp, Scheme.Hom.id_appTop]
    change (((G ↘ Spec R).appTop ≫ p.left.appTop) ≫ (Scheme.ΓSpecIso R).hom)
      ((Scheme.ΓSpecIso R).inv r) = r
    rw [h, Category.id_comp, Iso.inv_hom_id_apply]
  refine ⟨((C.map c) + (P.map c) * A).det - 1, fun g ↦ ?_⟩
  have hA : (ev g).mapMatrix A = generalLinearRealPointHom G n f g :=
    Matrix.ext fun i j ↦ ha i j g
  have hm (D : Matrix (Fin n) (Fin n) ℝ) : (ev g).mapMatrix (D.map c) = D :=
    Matrix.ext fun i j ↦ hc g (D i j)
  change ev g (((C.map c) + (P.map c) * A).det - 1) = _
  rw [map_sub, map_one, RingHom.map_det]
  change ((ev g).mapMatrix (C.map c + P.map c * A)).det - 1 = _
  rw [map_add, map_mul, hm, hm, hA]

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero eigenvalue of a diagonalizable real matrix gives a spectral
idempotent commuting with its whole centralizer. The trace of the
projected matrix detects that eigenvalue.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_commuting_eigenprojector_trace_ne_zero
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (e : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (w : Fin n → ℝ)
    (he : ∀ i, A *ᵥ e i = w i • e i) (i : Fin n) (hi : w i ≠ 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsIdempotentElem P ∧
      (∀ B, Commute A B → Commute P B) ∧ (P * A).trace ≠ 0 := by
  classical
  let M := Matrix (Fin n) (Fin n) ℝ
  let E : M ≃ₐ[ℝ] M := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv e)
  have hA : E A = Matrix.diagonal w := by
    ext j k
    change LinearMap.toMatrixAlgEquiv e (Matrix.toLinAlgEquiv' A) j k = _
    rw [LinearMap.toMatrixAlgEquiv_apply, Matrix.toLinAlgEquiv'_apply, he k,
      map_smul, Finsupp.smul_apply, e.repr_self]
    by_cases h : j = k
    · subst k
      simp
    · simp [Matrix.diagonal_apply, h, Ne.symm h]
  let q (j : Fin n) : ℝ := if w j = w i then 1 else 0
  let Q : M := Matrix.diagonal q
  let P := E.symm Q
  have hP : E P = Q := E.apply_symm_apply Q
  refine ⟨P, ?_, ?_, ?_⟩
  · change P * P = P
    apply E.injective
    rw [map_mul, hP, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases h : w j = w i <;> simp [q, h]
  · intro B h
    change P * B = B * P
    apply E.injective
    rw [map_mul, map_mul, hP]
    have hB := congrArg E h.eq
    rw [map_mul, map_mul, hA] at hB
    ext j k
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : w j = w k
    · rw [show q j = q k by simp only [q, h], mul_comm]
    · have hentry := congrArg (fun T : M ↦ T j k) hB
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
      have hz : E B j k = 0 := (mul_eq_zero.mp (show (w j - w k) * E B j k = 0 by
        rw [sub_mul, hentry, mul_comm (w k), sub_self])).resolve_left (sub_ne_zero.mpr h)
      rw [hz, zero_mul, mul_zero]
  · have htr (B : M) : (E B).trace = B.trace :=
      (LinearMap.trace_eq_matrix_trace ℝ e (Matrix.toLin' B)).symm.trans (Matrix.trace_toLin'_eq B)
    rw [← htr (P * A), map_mul, hP, hA, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    change (∑ j, (if w j = w i then (1 : ℝ) else 0) * w j) ≠ 0
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2),
      Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (Finset.card_ne_zero_of_mem
      (show i ∈ Finset.univ.filter (fun j ↦ w j = w i) by simp))) hi

end Langlands.RealCoveringGroups
