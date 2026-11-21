import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinGroupTopology
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinNormalizerComparison
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.CliffordVectorProducts
import LanglandsLean.AlgebraicGroups.ReductiveGroups.RationalSubgroupClosure
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # The algebraic closure of the left multiplication representation of Spin -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Scheme WithConv
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open TauCeti.GeneralLinear
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.ClassicalAndExceptionalGroups

variable {V : Type} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (CliffordAlgebra Q))

/-- The faithful matrix action of Spin by left multiplication in the
original Clifford algebra.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
def spinLeftMultiplicationMatrices : spinGroup Q →* Matrix.GeneralLinearGroup (Fin n) ℝ :=
  (Units.map ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
    (Algebra.lmul ℝ (CliffordAlgebra Q))).toMonoidHom).comp (spinGroup.toUnits (Q := Q))

/-- The Clifford left multiplication representation is injective.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
theorem injective_spinLeftMultiplicationMatrices :
    Function.Injective (spinLeftMultiplicationMatrices Q b) :=
  (Units.map_injective ((LinearMap.toMatrixAlgEquiv b).injective.comp
    Algebra.lmul_injective)).comp spinGroup.toUnits_injective

/-- The Clifford left multiplication representation is continuous for
the Clifford module topology.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
theorem continuous_spinLeftMultiplicationMatrices [FiniteDimensional ℝ V]
    [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)] :
    Continuous (spinLeftMultiplicationMatrices Q b) := by
  let f := spinLeftMultiplicationMatrices Q b
  let m := ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
    (Algebra.lmul ℝ (CliffordAlgebra Q))).toLinearMap
  have hm : Continuous m := IsModuleTopology.continuous_of_linearMap m
  have hv : Continuous (fun x : spinGroup Q ↦ (f x : Matrix (Fin n) (Fin n) ℝ)) :=
    hm.comp continuous_subtype_val
  let : IsTopologicalGroup (spinGroup Q) := isTopologicalGroup_spinGroup Q
  refine Units.continuous_iff.mpr ⟨hv, (hv.comp continuous_inv).congr fun x ↦ ?_⟩
  exact congrArg Units.val (map_inv f x)

private def spinCliffordCoordinateHom :
    spinGroup Q →* WithConv (coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℝ) :=
  ((pointsMulEquiv (R := ℝ) n).symm.toMonoidHom).comp (spinLeftMultiplicationMatrices Q b)

/-- The closed real subgroup scheme obtained from the left multiplication
representation of the original real Spin group.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
abbrev spinCliffordClosure : Grp (Over (Spec (CommRingCat.of ℝ))) :=
  rationalSubgroupClosure (spinCliffordCoordinateHom Q b).range

/-- The closed immersion of the Clifford closure into the matrix group. -/
abbrev spinCliffordClosureInclusion :
    spinCliffordClosure Q b ⟶ groupScheme ℝ n :=
  TauCeti.CommHopfAlgCat.quotientSpecι _ (rationalSubgroupVanishingHopfIdeal
    (spinCliffordCoordinateHom Q b).range)

/-- The Clifford closure is smooth over the real field.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
theorem smooth_spinCliffordClosure : Smooth (spinCliffordClosure Q b).X.hom :=
  smooth_rationalSubgroupClosure _

/-- The Clifford closure of a connected real Spin group is geometrically
connected.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
theorem geometricallyConnected_spinCliffordClosure [FiniteDimensional ℝ V]
    [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)]
    [PreconnectedSpace (spinGroup Q)] :
    GeometricallyConnected (spinCliffordClosure Q b).X.hom := by
  let h := spinCliffordCoordinateHom Q b
  let e : WithConv (coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℝ) ≃*
      Matrix.GeneralLinearGroup (Fin n) ℝ := pointsMulEquiv n
  let p : h.range → Matrix.GeneralLinearGroup (Fin n) ℝ := fun x ↦ e x.val
  let : TopologicalSpace h.range := TopologicalSpace.induced p inferInstance
  have hp : Continuous p := continuous_induced_dom
  have hh : Continuous h.rangeRestrict := continuous_induced_rng.mpr (by
    have he : p ∘ h.rangeRestrict = spinLeftMultiplicationMatrices Q b :=
      funext fun x ↦ e.apply_symm_apply _
    rw [he]
    exact continuous_spinLeftMultiplicationMatrices Q b)
  let : PreconnectedSpace h.range := preconnectedSpace_iff_univ.mpr (by
    rw [← Set.range_eq_univ.mpr h.rangeRestrict_surjective]
    exact isPreconnected_range hh)
  apply geometricallyConnected_rationalSubgroupClosure h.range
  intro a
  exact ((continuous_generalLinear_coordinate_eval n a).comp hp).congr fun x ↦
    congrArg (fun y : WithConv (coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℝ) ↦ y.ofConv a)
      (e.symm_apply_apply x.val)

/-- Every left multiplication matrix of a real Spin element is the image
of a real point of the Clifford closure.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
theorem exists_spinCliffordClosure_realPoint (x : spinGroup Q) :
    ∃ p : specOver ℝ ℝ ⟶ (spinCliffordClosure Q b).X,
      schemePointsMulEquiv n ℝ (p ≫ (spinCliffordClosureInclusion Q b).hom.hom) =
        spinLeftMultiplicationMatrices Q b x := by
  let h := spinCliffordCoordinateHom Q b
  obtain ⟨p, hp⟩ := rationalSubgroupClosure_factors_point h.range
    ⟨h x, ⟨x, rfl⟩⟩
  refine ⟨p, ?_⟩
  rw [show p ≫ (spinCliffordClosureInclusion Q b).hom.hom =
      groupSchemePointMulEquiv n ℝ (h x) from hp,
    schemePointsMulEquiv_groupSchemePointMulEquiv]
  exact (pointsMulEquiv n).apply_symm_apply _

/-- A regular function vanishing on the real Spin matrices vanishes
on every point of their Clifford closure.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
theorem spinCliffordClosure_coordinate_eq_zero
    {K : Type} [CommRing K] [Algebra ℝ K]
    (a : coordinateHopfAlgebra ℝ n)
    (ha : ∀ x : spinGroup Q,
      ((pointsMulEquiv (R := ℝ) n).symm (spinLeftMultiplicationMatrices Q b x)).ofConv a = 0)
    (p : specOver ℝ K ⟶ (spinCliffordClosure Q b).X) :
    ((groupSchemePointMulEquiv n K).symm
      (p ≫ (spinCliffordClosureInclusion Q b).hom.hom)).ofConv a = 0 := by
  let H := coordinateHopfAlgebra ℝ n
  let h := spinCliffordCoordinateHom Q b
  let I := rationalSubgroupVanishingHopfIdeal h.range
  let j := (CommHopfAlgCat.mkQuotient H I).hom
  have hmem : a ∈ I.toIdeal := (mem_rationalSubgroupVanishingHopfIdeal h.range a).mpr (by
    rintro ⟨y, x, rfl⟩
    exact ha x)
  have hj : j.toAlgHom a = 0 := by
    change (CommHopfAlgCat.mkQuotient H I).hom a = 0
    rw [CommHopfAlgCat.mkQuotient_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let q := (Spec.mapMulEquiv (R := ℝ) (S := H ⧸ I.toIdeal) (T := K)).symm p
  have hq : Spec.mapMulEquiv q = p := MulEquiv.apply_symm_apply _ _
  let i := (spinCliffordClosureInclusion Q b).hom.hom
  have hcomp : groupSchemePointMulEquiv n K (BialgHom.mapDomain j q) =
      Spec.mapMulEquiv q ≫ i :=
    TauCeti.CommHopfAlgCat.mapMulEquiv_mapDomain (CommAlgCat.of ℝ K) j q
  have hp : groupSchemePointMulEquiv n K (BialgHom.mapDomain j q) = p ≫ i :=
    hcomp.trans (congrArg (fun t : specOver ℝ K ⟶ (spinCliffordClosure Q b).X ↦ t ≫ i) hq)
  have hval : (groupSchemePointMulEquiv n K).symm (p ≫ i) = BialgHom.mapDomain j q :=
    (groupSchemePointMulEquiv n K).injective
      (((groupSchemePointMulEquiv n K).apply_symm_apply _).trans hp.symm)
  calc
    _ = q.ofConv (j.toAlgHom a) :=
      congrArg (fun x : WithConv (H →ₐ[ℝ] K) ↦ x.ofConv a) hval
    _ = 0 := by rw [hj, map_zero]

private def matrixAndInverseEntries {A : Type} [CommRing A]
    (g : Matrix.GeneralLinearGroup (Fin n) A) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) → A :=
  Sum.elim (fun ij ↦ g.val ij.1 ij.2) (fun ij ↦ g⁻¹.val ij.1 ij.2)

private def genericEntries (n : ℕ) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) → coordinateHopfAlgebra ℝ n :=
  let c := fun ij ↦ coordinateHopfAlgebraAlgEquiv ℝ n
    (coordinateRingMap ℝ n (MvPolynomial.X ij))
  Sum.elim c (fun ij ↦ HopfAlgebra.antipode ℝ (c ij))

private theorem eval_genericEntries {A : Type} [CommRing A] [Algebra ℝ A]
    (f : WithConv (coordinateHopfAlgebra ℝ n →ₐ[ℝ] A))
    (P : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ) :
    f.ofConv (MvPolynomial.aeval (genericEntries n) P) =
      MvPolynomial.aeval (matrixAndInverseEntries (pointsMulEquiv n f)) P := by
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext ij
  cases ij with
  | inl ij => exact (pointToGeneralLinear_apply n f ij.1 ij.2).symm
  | inr ij => exact (coe_inv_pointsMulEquiv_apply n f ij.1 ij.2).symm

/-- Polynomial identities in the entries of the matrix and its inverse
that hold on the real Spin group hold on its Clifford closure.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
theorem spinCliffordClosure_polynomial_eq_zero
    {K : Type} [CommRing K] [Algebra ℝ K]
    (P : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ)
    (hP : ∀ x : spinGroup Q, MvPolynomial.aeval
      (matrixAndInverseEntries (spinLeftMultiplicationMatrices Q b x)) P = 0)
    (p : specOver ℝ K ⟶ (spinCliffordClosure Q b).X) :
    MvPolynomial.aeval (matrixAndInverseEntries
      (schemePointsMulEquiv n K (p ≫ (spinCliffordClosureInclusion Q b).hom.hom))) P = 0 := by
  apply (eval_genericEntries _ P).symm.trans
  apply spinCliffordClosure_coordinate_eq_zero Q b _ _ p
  intro x
  rw [eval_genericEntries, MulEquiv.apply_symm_apply]
  exact hP x

private abbrev EntryPolynomial (n : ℕ) :=
  MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ

private def matrixPolynomialEval (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (EntryPolynomial n) →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (MvPolynomial.aeval (matrixAndInverseEntries g)).mapMatrix

private def matrixPolynomialLinear (f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
    Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) (EntryPolynomial n)) :
    Matrix (Fin n) (Fin n) (EntryPolynomial n) :=
  Matrix.of fun i j ↦ ∑ k, ∑ l,
    MvPolynomial.C (f (Matrix.single k l 1) i j) * P k l

private theorem matrixPolynomialEval_linear
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) (EntryPolynomial n)) :
    matrixPolynomialEval g (matrixPolynomialLinear f P) = f (matrixPolynomialEval g P) := by
  have h : f (matrixPolynomialEval g P) = ∑ k, ∑ l,
      (matrixPolynomialEval g P k l) • f (Matrix.single k l 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (matrixPolynomialEval g P)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    let d : ℝ := matrixPolynomialEval g P k l
    change f (Matrix.single k l d) = d • f (Matrix.single k l 1)
    rw [← map_smul]
    apply congrArg f
    simpa only [smul_eq_mul, mul_one] using (Matrix.smul_single d k l (1 : ℝ)).symm
  ext i j
  rw [h]
  simp only [matrixPolynomialEval, AlgHom.mapMatrix_apply, Matrix.map_apply,
    matrixPolynomialLinear, Matrix.of_apply, map_sum, map_mul, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

private def genericMatrixPolynomial (n : ℕ) :
    Matrix (Fin n) (Fin n) (EntryPolynomial n) :=
  Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))

private def genericInversePolynomial (n : ℕ) :
    Matrix (Fin n) (Fin n) (EntryPolynomial n) :=
  Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (i, j))

@[simp] private theorem matrixPolynomialEval_genericMatrix
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    matrixPolynomialEval g (genericMatrixPolynomial n) = g.val := by
  ext i j
  exact MvPolynomial.aeval_X _ _

@[simp] private theorem matrixPolynomialEval_genericInverse
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    matrixPolynomialEval g (genericInversePolynomial n) = g⁻¹.val := by
  ext i j
  exact MvPolynomial.aeval_X _ _

private theorem spinCliffordClosure_matrixPolynomial_eq
    (P S : Matrix (Fin n) (Fin n) (EntryPolynomial n))
    (h : ∀ x : spinGroup Q, matrixPolynomialEval (spinLeftMultiplicationMatrices Q b x) P =
      matrixPolynomialEval (spinLeftMultiplicationMatrices Q b x) S)
    (p : specOver ℝ ℝ ⟶ (spinCliffordClosure Q b).X) :
    let g := schemePointsMulEquiv n ℝ (p ≫ (spinCliffordClosureInclusion Q b).hom.hom)
    matrixPolynomialEval g P = matrixPolynomialEval g S := by
  intro g
  ext i j
  apply sub_eq_zero.mp
  have hz := spinCliffordClosure_polynomial_eq_zero Q b (P i j - S i j)
    (fun x ↦ by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun m : Matrix (Fin n) (Fin n) ℝ ↦ m i j) (h x)) p
  rw [map_sub] at hz
  exact hz

private def leftMultiplicationMatrix : CliffordAlgebra Q →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul ℝ (CliffordAlgebra Q))

private def recoverMultiplier : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] CliffordAlgebra Q :=
  (LinearMap.applyₗ (R := ℝ) (1 : CliffordAlgebra Q)).comp
    (LinearMap.toMatrixAlgEquiv b).symm.toLinearMap

private theorem recoverMultiplier_leftMultiplicationMatrix (x : CliffordAlgebra Q) :
    recoverMultiplier Q b (leftMultiplicationMatrix Q b x) = x := by
  change ((LinearMap.toMatrixAlgEquiv b).symm
    (LinearMap.toMatrixAlgEquiv b (Algebra.lmul ℝ (CliffordAlgebra Q) x))) 1 = x
  rw [AlgEquiv.symm_apply_apply]
  exact mul_one x

private def constantMatrixPolynomial (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (EntryPolynomial n) :=
  M.map MvPolynomial.C

@[simp] private theorem matrixPolynomialEval_constant
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixPolynomialEval g (constantMatrixPolynomial M) = M := by
  ext i j
  exact MvPolynomial.aeval_C _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Every real point of the Clifford closure comes from an element of the
original Clifford Spin group.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
theorem exists_spinElement_of_spinCliffordClosure_realPoint [FiniteDimensional ℝ V] [Nontrivial V]
    (hQ : Q.Nondegenerate) (p : specOver ℝ ℝ ⟶ (spinCliffordClosure Q b).X) :
    ∃ x : spinGroup Q,
      schemePointsMulEquiv n ℝ (p ≫ (spinCliffordClosureInclusion Q b).hom.hom) =
        spinLeftMultiplicationMatrices Q b x := by
  let A := CliffordAlgebra Q
  let L := leftMultiplicationMatrix Q b
  let E := recoverMultiplier Q b
  have hEL (x : A) : E (L x) = x := recoverMultiplier_leftMultiplicationMatrix Q b x
  have hL : Function.Injective L := (show Function.LeftInverse E L from hEL).injective
  let inc := CliffordAlgebra.ι Q
  let W := LinearMap.range inc
  let f : (specOver ℝ ℝ ⟶ (spinCliffordClosure Q b).X) →*
      Matrix.GeneralLinearGroup (Fin n) ℝ :=
    (schemePointsMulEquiv n ℝ).toMonoidHom.comp
      (((yonedaGrp.map (spinCliffordClosureInclusion Q b)).app (op (specOver ℝ ℝ))).hom)
  have hf (q : specOver ℝ ℝ ⟶ (spinCliffordClosure Q b).X) :
      f q = schemePointsMulEquiv n ℝ (q ≫ (spinCliffordClosureInclusion Q b).hom.hom) := rfl
  let g := f p
  have hg : ∀ x : spinGroup Q, (spinLeftMultiplicationMatrices Q b x).val = L x := fun _ ↦ rfl
  have hgi : ∀ x : spinGroup Q, (spinLeftMultiplicationMatrices Q b x)⁻¹.val =
      L (x⁻¹ : spinGroup Q) := fun x ↦ by
    rw [← map_inv, hg]
  let X := genericMatrixPolynomial n
  let Y := genericInversePolynomial n
  have hleft (q : specOver ℝ ℝ ⟶ (spinCliffordClosure Q b).X) :
      L (E (f q).val) = (f q).val := by
    let F := L.toLinearMap.comp E
    have h := spinCliffordClosure_matrixPolynomial_eq Q b (matrixPolynomialLinear F X) X
      (fun x ↦ by
        simp only [matrixPolynomialEval_linear, X, matrixPolynomialEval_genericMatrix, hg]
        exact congrArg L (hEL x)) q
    simp only [← hf, matrixPolynomialEval_linear, X, matrixPolynomialEval_genericMatrix] at h
    exact h
  have hleftInv : L (E g⁻¹.val) = g⁻¹.val := by
    have h := hleft p⁻¹
    rwa [map_inv] at h
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl ((CliffordAlgebra.even Q).toSubmodule)
  let S := (CliffordAlgebra.even Q).toSubmodule.projection C hC
  have heven : E g.val ∈ CliffordAlgebra.even Q := by
    let F := L.toLinearMap.comp (S.comp E)
    have h := spinCliffordClosure_matrixPolynomial_eq Q b (matrixPolynomialLinear F X) X
      (fun x ↦ by
        simp only [matrixPolynomialEval_linear, X, matrixPolynomialEval_genericMatrix, hg]
        exact congrArg L ((congrArg S (hEL x)).trans
          (Submodule.projection_apply_of_mem_left hC (spinGroup.mem_even x.property)))) p
    simp only [← hf, matrixPolynomialEval_linear, X, matrixPolynomialEval_genericMatrix] at h
    have hs : S (E g.val) = E g.val := hL (h.trans (hleft p).symm)
    exact hs ▸ Submodule.projection_apply_mem hC (E g.val)
  have hrev : L (CliffordAlgebra.reverse (E g.val)) = g⁻¹.val := by
    let F := L.toLinearMap.comp (CliffordAlgebra.reverse.comp E)
    have h := spinCliffordClosure_matrixPolynomial_eq Q b (matrixPolynomialLinear F X) Y
      (fun x ↦ by
        simp only [matrixPolynomialEval_linear, X, Y, matrixPolynomialEval_genericMatrix,
          matrixPolynomialEval_genericInverse, hg, hgi]
        change L (CliffordAlgebra.reverse (E (L x))) = L (star (x : A))
        rw [hEL, CliffordAlgebra.star_def, spinGroup.involute_eq x.property]) p
    simp only [← hf, matrixPolynomialEval_linear, X, Y, matrixPolynomialEval_genericMatrix,
      matrixPolynomialEval_genericInverse] at h
    exact h
  have hright : E g.val * E g⁻¹.val = 1 := hL (by
    rw [map_mul, map_one, hleft p, hleftInv]
    exact congrArg Units.val (mul_inv_cancel g))
  have hleft' : E g⁻¹.val * E g.val = 1 := hL (by
    rw [map_mul, map_one, hleftInv, hleft p]
    exact congrArg Units.val (inv_mul_cancel g))
  let u : Aˣ := ⟨E g.val, E g⁻¹.val, hright, hleft'⟩
  have hnorm : CliffordAlgebra.reverse (u : A) * (u : A) = 1 := by
    change CliffordAlgebra.reverse (E g.val) * E g.val = 1
    rw [hL (hrev.trans hleftInv.symm)]
    exact hleft'
  let T := inc.comp (cliffordVectorProjection Q)
  have hT (w : A) (hw : w ∈ W) : T w = w := by
    obtain ⟨v, rfl⟩ := hw
    change inc (cliffordVectorProjection Q (inc v)) = inc v
    rw [cliffordVectorProjection_ι]
  have hpW (q : specOver ℝ ℝ ⟶ (spinCliffordClosure Q b).X) (v : V) :
      E (f q).val * inc v * E (f q)⁻¹.val ∈ W := by
    let F := L.toLinearMap.comp (T.comp E)
    let P := X * constantMatrixPolynomial (L (inc v)) * Y
    have h := spinCliffordClosure_matrixPolynomial_eq Q b (matrixPolynomialLinear F P) P
      (fun x ↦ by
        simp only [matrixPolynomialEval_linear, P, X, Y, map_mul,
          matrixPolynomialEval_genericMatrix, matrixPolynomialEval_genericInverse,
          matrixPolynomialEval_constant, hg, hgi]
        let a : A := (x : A) * inc v * (x⁻¹ : spinGroup Q)
        have ha : L (x : A) * L (inc v) * L (x⁻¹ : spinGroup Q) = L a := by
          simp only [a, map_mul]
        change L (T (E (L (x : A) * L (inc v) * L (x⁻¹ : spinGroup Q)))) = _
        rw [ha, hEL, hT a ⟨(spinVectorAction Q x : Module.End ℝ V) v,
          ι_spinVectorAction Q x v⟩]) q
    have hi : L (E (f q)⁻¹.val) = (f q)⁻¹.val := by
      have h' := hleft q⁻¹
      rwa [map_inv] at h'
    have hp : matrixPolynomialEval (f q) P = L (E (f q).val * inc v * E (f q)⁻¹.val) := by
      rw [map_mul L, map_mul L, hleft q, hi]
      simp only [P, X, Y, map_mul, matrixPolynomialEval_genericMatrix,
        matrixPolynomialEval_genericInverse, matrixPolynomialEval_constant]
    have h' : F (matrixPolynomialEval (f q) P) = matrixPolynomialEval (f q) P := by
      simpa only [← hf, matrixPolynomialEval_linear] using h
    rw [hp] at h'
    let a := E (f q).val * inc v * E (f q)⁻¹.val
    have ha : T a = a := by
      have hf : L (T (E (L a))) = L a := h'
      rwa [hEL, hL.eq_iff] at hf
    exact ⟨cliffordVectorProjection Q a, ha⟩
  have hpres : ConjAct.toConjAct u • W ≤ W := by
    rw [Submodule.pointwise_smul_def, Submodule.map_le_iff_le_comap]
    rintro _ ⟨v, rfl⟩
    exact hpW p v
  have hinvPres : (ConjAct.toConjAct u)⁻¹ • W ≤ W := by
    rw [Submodule.pointwise_smul_def, Submodule.map_le_iff_le_comap]
    rintro _ ⟨v, rfl⟩
    have h := hpW p⁻¹ v
    rw [map_inv, inv_inv] at h
    exact h
  have hnormalize : ConjAct.toConjAct u • W = W := by
    apply le_antisymm hpres
    intro w hw
    let c := ConjAct.toConjAct u
    exact (Submodule.mem_smul_pointwise_iff_exists w c W).mpr
      ⟨c⁻¹ • w, hinvPres (Submodule.smul_mem_pointwise_smul w c⁻¹ W hw), smul_inv_smul c w⟩
  have hu : (u : A) ∈ spinGroup Q :=
    (mem_spinGroup_iff_even_norm_one_normalizes_over_field Q hQ u).mpr ⟨heven, hnorm, hnormalize⟩
  refine ⟨⟨(u : A), hu⟩, ?_⟩
  apply Units.ext
  exact (hleft p).symm

local instance cliffordPointOver (G : Grp (Over (Spec (CommRingCat.of ℝ)))) :
    G.X.left.Over (Spec (CommRingCat.of ℝ)) := ⟨G.X.hom⟩

local instance cliffordPointGrp (G : Grp (Over (Spec (CommRingCat.of ℝ)))) :
    GrpObj (G.X.left.asOver (Spec (CommRingCat.of ℝ))) := G.grp

local instance cliffordPointTopology (G : Grp (Over (Spec (CommRingCat.of ℝ)))) :
    TopologicalSpace (specOver ℝ ℝ ⟶ G.X) := realPointsTopology G.X.left

set_option backward.isDefEq.respectTransparency false in
/-- The real points of the Clifford closure are isomorphic as a topological
group to the original Clifford Spin group.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
theorem nonempty_spinCliffordClosure_realPointMulHomeomorph [FiniteDimensional ℝ V]
    [Nontrivial V]
    [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)]
    (hQ : Q.Nondegenerate) :
    Nonempty ((specOver ℝ ℝ ⟶ (spinCliffordClosure Q b).X) ≃ₜ* spinGroup Q) := by
  let G := (spinCliffordClosure Q b).X.left
  let : TopologicalSpace (points ℝ G ℝ) := realPointsTopology G
  let j := spinCliffordClosureInclusion Q b
  let : IsClosedImmersion j.hom.hom.left :=
    inferInstanceAs (IsClosedImmersion (spinCliffordClosureInclusion Q b).hom.hom.left)
  let f := generalLinearRealPointHom G n j
  let g := spinLeftMultiplicationMatrices Q b
  have hf := isClosedEmbedding_generalLinearRealPointHom G n j
  have hfg : ∀ p, f p ∈ g.range := fun p ↦ by
    obtain ⟨x, hx⟩ := exists_spinElement_of_spinCliffordClosure_realPoint Q b hQ p
    exact ⟨x, hx.symm⟩
  let F := f.codRestrict g.range hfg
  have hF : Function.Bijective F := by
    refine ⟨fun p q hpq ↦ hf.injective (congrArg Subtype.val hpq), ?_⟩
    rintro ⟨_, x, rfl⟩
    obtain ⟨p, hp⟩ := exists_spinCliffordClosure_realPoint Q b x
    exact ⟨p, Subtype.ext hp⟩
  let e := (MulEquiv.ofBijective F hF).trans
    (MonoidHom.ofInjective (injective_spinLeftMultiplicationMatrices Q b)).symm
  have he (p) : g (e p) = f p :=
    MonoidHom.apply_ofInjective_symm (injective_spinLeftMultiplicationMatrices Q b) _
  refine ⟨{ toMulEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · apply continuous_induced_rng.mpr
    let : IsModuleTopology ℝ (Matrix (Fin n) (Fin n) ℝ) :=
      inferInstanceAs (IsModuleTopology ℝ (Fin n → Fin n → ℝ))
    let : ContinuousAdd (CliffordAlgebra Q) := IsModuleTopology.toContinuousAdd ℝ _
    have hE : Continuous (recoverMultiplier Q b) :=
      IsModuleTopology.continuous_of_linearMap _
    refine ((hE.comp Units.continuous_val).comp hf.continuous).congr fun p ↦ ?_
    change recoverMultiplier Q b (f p).val = (e p : CliffordAlgebra Q)
    rw [← he]
    exact recoverMultiplier_leftMultiplicationMatrix Q b (e p)
  · apply hf.isEmbedding.continuous_iff.mpr
    exact (continuous_spinLeftMultiplicationMatrices Q b).congr fun x ↦ by
      have h := he (e.symm x)
      rwa [MulEquiv.apply_symm_apply] at h

set_option backward.isDefEq.respectTransparency false in
/-- The complex center of the Clifford closure contains two distinct
points when the real form represents one.

Blueprint: classical_and_exceptional_groups.spin_clifford_closure
-/
theorem nontrivial_spinCliffordClosure_complexCenter (i : Fin n) (v : V) (hv : Q v = 1) :
    Nontrivial (Subgroup.center (specOver ℝ ℂ ⟶ (spinCliffordClosure Q b).X)) := by
  let A := CliffordAlgebra Q
  let L := leftMultiplicationMatrix Q b
  have hprod : ([-v, v].map (CliffordAlgebra.ι Q)).prod = (-1 : A) := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      map_neg, neg_mul, CliffordAlgebra.ι_sq_scalar, hv, map_one]
  have hspin : (-1 : A) ∈ spinGroup Q := hprod ▸ vector_product_mem_spinGroup Q [-v, v]
    (by
      intro w hw
      have hw' : w = -v ∨ w = v := by simpa using hw
      rcases hw' with rfl | rfl <;> simp [hv])
    (by change Even 2; decide) (by simp [hv])
  let x : spinGroup Q := ⟨-1, hspin⟩
  obtain ⟨p, hp⟩ := exists_spinCliffordClosure_realPoint Q b x
  let φ := Algebra.ofId ℝ ℂ
  let j := spinCliffordClosureInclusion Q b
  let z : specOver ℝ ℂ ⟶ (spinCliffordClosure Q b).X :=
    (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (CommRingCat.of ℝ)) ≫ p
  let f := generalLinearPointHom (spinCliffordClosure Q b).X.left n ℂ j
  let : IsClosedImmersion j.hom.hom.left :=
    inferInstanceAs (IsClosedImmersion (spinCliffordClosureInclusion Q b).hom.hom.left)
  have hf : Function.Injective f :=
    injective_generalLinearPointHom (spinCliffordClosure Q b).X.left n ℂ j
  have hz : f z = Matrix.GeneralLinearGroup.map φ.toRingHom
      (spinLeftMultiplicationMatrices Q b x) := by
    change schemePointsMulEquiv n ℂ (_ ≫ p ≫ j.hom.hom) = _
    rw [schemePointsMulEquiv_mapValue, hp]
  have hR : (spinLeftMultiplicationMatrices Q b x).val = -1 := by
    change L (-1 : A) = -1
    rw [map_neg, map_one]
  have hC : (f z).val = -1 := by
    ext a c
    rw [hz, Matrix.GeneralLinearGroup.map_apply]
    change φ ((spinLeftMultiplicationMatrices Q b x).val a c) = (-1 : Matrix (Fin n) (Fin n) ℂ) a c
    rw [hR]
    by_cases h : a = c <;> simp [h]
  have hcentral : z ∈ Subgroup.center (specOver ℝ ℂ ⟶ (spinCliffordClosure Q b).X) := by
    have hc : f z ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
        ⟨-1, by rw [map_neg, map_one, hC]⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply hf
    simpa only [map_mul] using Subgroup.mem_center_iff.mp hc (f y)
  have hne : z ≠ 1 := by
    intro he
    have hz1 : f z = 1 := (congrArg f he).trans (map_one f)
    have hm : (-1 : Matrix (Fin n) (Fin n) ℂ) = 1 := hC.symm.trans (congrArg Units.val hz1)
    have hd := congrArg (fun m : Matrix (Fin n) (Fin n) ℂ ↦ m i i) hm
    norm_num [Matrix.one_apply] at hd
  exact ⟨⟨⟨z, hcentral⟩, 1, fun h ↦ hne (congrArg Subtype.val h)⟩⟩

end Langlands.ClassicalAndExceptionalGroups
