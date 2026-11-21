import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixDeterminantCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection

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
  let c : Matrix n n ℝ →ₐ[ℝ] Matrix n n ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
  let L := c.toLinearMap.toContinuousLinearMap
  have hg : HasDerivAt (fun t ↦ c (f t)) (c A) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hf
  have hg0 : c (f 0) = 1 := by rw [h0, map_one]
  have hc := hasDerivAt_matrix_det_of_one _ _ hg0 hg
  have h : HasDerivAt (fun t ↦ (c (f t)).det.re) (Matrix.trace (c A)).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
  have heq (M : Matrix n n ℝ) : (c M).det.re = M.det := by
    change ((Complex.ofRealHom.mapMatrix M).det).re = _
    rw [← RingHom.map_det]
    rfl
  have htrace : (Matrix.trace (c A)).re = Matrix.trace A := by
    change (Matrix.trace (A.map Complex.ofRealHom)).re = _
    rw [← AddMonoidHom.map_trace Complex.ofRealHom]
    rfl
  simpa only [heq, htrace] using h

set_option backward.isDefEq.respectTransparency false in
/-- The determinant of a real matrix exponential is the scalar
exponential of the matrix trace.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem realMatrix_det_exp_smul (A : Matrix n n ℝ) (t : ℝ) :
    (NormedSpace.exp (t • A)).det = Real.exp (t * Matrix.trace A) := by
  let : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.complete ℝ _
  let f (s : ℝ) := NormedSpace.exp (s • A)
  have h0 : f 0 = 1 := by simp [f]
  have hd : HasDerivAt f A 0 := by
    simpa only [f, zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const A (0 : ℝ)
  have hreal := hasDerivAt_realMatrix_det_of_one f A h0 hd
  have hcomplex : HasDerivAt (fun s ↦ ((f s).det : ℂ)) ((Matrix.trace A : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal
  have hm (s u : ℝ) : ((f (s + u)).det : ℂ) = ((f s).det : ℂ) * ((f u).det : ℂ) := by
    change ((NormedSpace.exp ((s + u) • A)).det : ℂ) = _
    rw [add_smul, NormedSpace.exp_add_of_commute
      ((Commute.refl A).smul_left s |>.smul_right u), Matrix.det_mul, Complex.ofReal_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_exp, Complex.ofReal_mul]
  exact oneParameter_complex_eq_exp_of_hasDerivAt_zero
    (fun s ↦ ((f s).det : ℂ)) ((Matrix.trace A : ℝ) : ℂ) (by simp [h0]) hm hcomplex t

/-- An intertwiner of square matrices intertwines their exponentials.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem matrix_exp_mul_eq_mul_exp_of_mul_eq
    {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin m) ℝ) (h : A * U = U * B) :
    NormedSpace.exp A * U = U * NormedSpace.exp B := by
  let : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  let : CompleteSpace (Matrix (Fin m) (Fin m) ℝ) := FiniteDimensional.complete ℝ _
  let F : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := fun X ↦ X * U
      map_add' := fun X Y ↦ Matrix.add_mul X Y U
      map_smul' := fun t X ↦ Matrix.smul_mul t X U }
  let K : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := fun X ↦ U * X
      map_add' := fun X Y ↦ Matrix.mul_add U X Y
      map_smul' := fun t X ↦ Matrix.mul_smul U t X }
  have hp (k : ℕ) : A ^ k * U = U * B ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h,
        Matrix.mul_assoc, ← pow_succ']
  have hA := F.toContinuousLinearMap.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hB := K.toContinuousLinearMap.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  change HasSum (fun k : ℕ ↦ (((k.factorial : ℝ)⁻¹) • A ^ k) * U) _ at hA
  change HasSum (fun k : ℕ ↦ U * (((k.factorial : ℝ)⁻¹) • B ^ k)) _ at hB
  simp only [Matrix.smul_mul, hp] at hA
  simp only [Matrix.mul_smul] at hB
  exact hA.unique hB

local notation "R" => CommRingCat.of ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The determinant of an algebraic matrix representation restricted to
a prescribed subspace and projected back to it is a regular function.
The inclusion and projection are expressed in fixed bases.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_evaluation_compressed_matrix_det_sub_one
    (G : Scheme) [G.Over (Spec R)] [GrpObj (G.asOver (Spec R))] {n m : ℕ}
    (f : Grp.mk (G.asOver (Spec R)) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
    (P : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin m) ℝ) :
    ∃ b : Γ(G, ⊤), ∀ g : points ℝ G ℝ, realPointsEvaluation G g b =
      (P * (generalLinearRealPointHom G n f g : Matrix (Fin n) (Fin n) ℝ) * U).det - 1 := by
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
  let P' := P.map c
  let U' := U.map c
  refine ⟨(P' * A * U').det - 1, fun g ↦ ?_⟩
  have hA : (ev g).mapMatrix A = generalLinearRealPointHom G n f g :=
    Matrix.ext fun i j ↦ ha i j g
  have hP : P'.map (ev g) = P := Matrix.ext fun i j ↦ hc g (P i j)
  have hU : U'.map (ev g) = U := Matrix.ext fun i j ↦ hc g (U i j)
  change ev g ((P' * A * U').det - 1) = _
  rw [map_sub, map_one, RingHom.map_det]
  change (((P' * A * U').map (ev g))).det - 1 = _
  rw [Matrix.map_mul, Matrix.map_mul]
  change (P'.map (ev g) * (ev g).mapMatrix A * U'.map (ev g)).det - 1 = _
  rw [hP, hA, hU]

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A nonzero real eigenvalue of a central element gives an invariant
matrix summand. Its trace separates that element from the derived ideal.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_matrixRestriction_of_central_eigenvector
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (d : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (Z : L) (hZ : Z ∈ center ℝ L) (v : Fin n → ℝ) (hv : v ≠ 0)
    (a : ℝ) (ha : a ≠ 0) (heig : d Z *ᵥ v = a • v) :
    ∃ (m : ℕ) (P : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin m) ℝ)
      (d' : L →ₗ⁅ℝ⁆ Matrix (Fin m) (Fin m) ℝ),
      P * U = 1 ∧ (∀ X, d X * U = U * d' X) ∧
      (∀ X ∈ derivedSeries ℝ L 1, (d' X).trace = 0) ∧ (d' Z).trace ≠ 0 := by
  let V := Fin n → ℝ
  let E : Matrix (Fin n) (Fin n) ℝ ≃ₐ[ℝ] Module.End ℝ V := Matrix.toLinAlgEquiv'
  let D := E.toLieEquiv.toLieHom.comp d
  let W := Module.End.eigenspace (D Z) a
  have hvW : v ∈ W := Module.End.mem_eigenspace_iff.mpr heig
  have hW (X : L) (x : V) (hx : x ∈ W) : D X x ∈ W := by
    have hc : Commute (D Z) (D X) := by
      apply sub_eq_zero.mp
      change ⁅D Z, D X⁆ = 0
      rw [← D.map_lie, ← lie_skew Z X, (mem_maxTrivSubmodule ℝ L L Z).mp hZ X,
        neg_zero, map_zero]
    apply Module.End.mem_eigenspace_iff.mpr
    calc
      D Z (D X x) = D X (D Z x) := LinearMap.congr_fun hc.eq x
      _ = a • D X x := by rw [Module.End.mem_eigenspace_iff.mp hx, map_smul]
  let F : L →ₗ⁅ℝ⁆ Module.End ℝ W :=
    { toFun := fun X ↦ (D X).restrict (hW X)
      map_add' := fun X Y ↦ by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact LinearMap.congr_fun (D.map_add X Y) x
      map_smul' := fun r X ↦ by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact LinearMap.congr_fun (D.map_smul r X) x
      map_lie' := by
        intro X Y
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact LinearMap.congr_fun (D.map_lie X Y) x }
  let m := Module.finrank ℝ W
  let b := Module.finBasis ℝ W
  let e := b.equivFun
  let d' := (Matrix.toLinAlgEquiv b).symm.toLieEquiv.toLieHom.comp F
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let U := LinearMap.toMatrix' (W.subtype.comp e.symm.toLinearMap)
  let P := LinearMap.toMatrix' (e.toLinearMap.comp p)
  have hp' (x : W) : p (x : V) = x := LinearMap.congr_fun hp x
  have hU (x : Fin m → ℝ) : U *ᵥ x = (e.symm x : V) := by
    change (Matrix.toLin' U) x = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  have hP (x : V) : P *ᵥ x = e (p x) := by
    change (Matrix.toLin' P) x = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  have hR (X : L) (x : Fin m → ℝ) : d' X *ᵥ x = e (F X (e.symm x)) := by
    let A := (Matrix.toLinAlgEquiv b).symm (F X)
    change A *ᵥ x = _
    have h := congrArg (fun f : Module.End ℝ W ↦ f (e.symm x))
      ((Matrix.toLinAlgEquiv b).apply_symm_apply (F X))
    change Matrix.toLinAlgEquiv b A (e.symm x) = F X (e.symm x) at h
    rw [Matrix.toLinAlgEquiv_apply] at h
    rw [← Module.Basis.equivFun_symm_apply] at h
    change e.symm (A *ᵥ e (e.symm x)) = F X (e.symm x) at h
    rw [e.apply_symm_apply] at h
    exact (e.apply_symm_apply _).symm.trans (congrArg e h)
  refine ⟨m, P, U, d', ?_, ?_, ?_, ?_⟩
  · apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec, hU, hP, hp', e.apply_symm_apply, one_mulVec]
  · intro X
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec, ← mulVec_mulVec, hU, hR, hU, e.symm_apply_apply]
    rfl
  · intro X hX
    let tr := (Matrix.traceLinearMap (Fin m) ℝ ℝ).comp d'.toLinearMap
    have hker : (derivedSeries ℝ L 1).toSubmodule ≤ tr.ker := by
      change (derivedSeries ℝ L 1).toLieSubalgebra.toSubmodule ≤ tr.ker
      rw [coe_derivedSeries_one_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, rfl⟩
      change Matrix.trace (d' ⁅x, y⁆) = 0
      rw [d'.map_lie, matrix_trace_commutator_zero]
    exact hker hX
  · have hscalar : F Z = a • (1 : Module.End ℝ W) := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact Module.End.mem_eigenspace_iff.mp x.property
    have hscalar' : d' Z = a • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      change (Matrix.toLinAlgEquiv b).symm (F Z) = _
      rw [hscalar, map_smul, map_one]
    let : Nontrivial W := ⟨⟨⟨v, hvW⟩, 0, fun h ↦ hv (congrArg Subtype.val h)⟩⟩
    have hm : 0 < m := Module.finrank_pos
    rw [hscalar', Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    exact mul_ne_zero ha (by exact_mod_cast hm.ne')

end Langlands.RealCoveringGroups
