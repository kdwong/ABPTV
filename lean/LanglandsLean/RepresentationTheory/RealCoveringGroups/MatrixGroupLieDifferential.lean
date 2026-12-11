import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieRegularity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LieGroups.ConnectedGeneration
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-! # The differential of a matrix representation preserving a bilinear form -/

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "Iₘ" => 𝓘(ℝ, M)

local instance (priority := 2000) matrixGroupLieDifferentialTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance matrixGroupLieDifferentialCompleteSpace : CompleteSpace M :=
  FiniteDimensional.complete ℝ _

/-- The differential of a smooth matrix representation, valued in
the matrix Lie algebra using the tangent equivalence for the units.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def matrixGroupLieDifferential (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f) :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ M :=
  LieGroups.unitsLieAlgebraEquiv.toLieHom.comp (LieGroups.homLieHom f hf)

/-- The matrix Lie differential is the derivative of the underlying
map to matrices at the identity.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem matrixGroupLieDifferential_apply (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (X : GroupLieAlgebra I G) :
    matrixGroupLieDifferential f hf X = mfderiv I Iₘ (fun g ↦ (f g : M)) 1 X := by
  let v : Mˣ → M := Units.val
  have hv : ContMDiff Iₘ Iₘ ∞ v := Units.contMDiff_val
  have h := mfderiv_comp_apply_of_eq (I := I) (I' := Iₘ) (I'' := Iₘ)
    (x := (1 : G)) (f := f) (g := v) (hv.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) (map_one f) X
  have hu := DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := M))
    (LieGroups.homLieDifferential (I := I) (J := Iₘ) f X)
  exact hu.trans h.symm

variable [BoundarylessManifold I G] [T2Space G]

/-- The matrix Lie differential is the derivative along an exponential line. -/
theorem matrixGroupLieDifferential_curve (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (X : GroupLieAlgebra I G) :
    HasDerivAt (fun t : ℝ ↦ (f (lieGroupExp (I := I) (t • X)) : M))
      (matrixGroupLieDifferential f hf X) 0 := by
  let m : G → M := fun g ↦ (f g : M)
  have hm : ContMDiff I Iₘ ∞ m := Units.contMDiff_val.comp hf
  have hm₀ : HasMFDerivAt I Iₘ m (LieGroups.lieExp ((0 : ℝ) • X))
      (mfderiv I Iₘ m 1) := by
    rw [zero_smul, LieGroups.lieExp_zero]
    exact (hm.mdifferentiableAt (x := (1 : G)) (by simp)).hasMFDerivAt
  have h := (hm₀.comp (0 : ℝ)
    (LieGroups.lieExp_smul_hasMFDerivAt_zero X)).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun t : ℝ ↦ m (LieGroups.lieExp (t • X)))
    (mfderiv I Iₘ m 1 ((1 : ℝ) • X)) 0 at h
  rw [one_smul] at h
  simpa only [m, matrixGroupLieDifferential_apply, lieGroupExp_eq_lieExp] using h

/-- An explicit matrix exponential on a tangent line determines the matrix differential. -/
theorem matrixGroupLieDifferential_eq_of_exp (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (X : GroupLieAlgebra I G) (B : M)
    (he : ∀ t : ℝ, (f (lieGroupExp (I := I) (t • X)) : M) = NormedSpace.exp (t • B)) :
    matrixGroupLieDifferential f hf X = B := by
  have h := matrixGroupLieDifferential_curve f hf X
  rw [funext he] at h
  exact h.unique (by simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
    hasDerivAt_exp_smul_const B (0 : ℝ))

/-- The differential of a representation preserving a bilinear form
is skew-adjoint for that form.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem matrixGroupLieDifferential_mem_skewAdjoint (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (B : M) (hB : ∀ g, (f g : M)ᵀ * B * (f g : M) = B) (X : GroupLieAlgebra I G) :
    matrixGroupLieDifferential f hf X ∈ skewAdjointMatricesLieSubalgebra B := by
  let γ : ℝ → M := fun t ↦ (f (lieGroupExp (I := I) (t • X)) : M)
  let A : M := matrixGroupLieDifferential f hf X
  let T : M →L[ℝ] M := (Matrix.transposeLinearEquiv J J ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hd : HasDerivAt γ A 0 := matrixGroupLieDifferential_curve f hf X
  have h₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have ht : HasDerivAt (fun t ↦ (γ t)ᵀ) Aᵀ 0 := T.hasFDerivAt.comp_hasDerivAt 0 hd
  have h := (ht.mul_const B).mul hd
  change HasDerivAt (fun t ↦ (γ t)ᵀ * B * γ t)
    (Aᵀ * B * γ 0 + ((γ 0)ᵀ * B) * A) 0 at h
  have he : (fun t ↦ (γ t)ᵀ * B * γ t) = fun _ : ℝ ↦ B := funext (fun t ↦ hB _)
  rw [he, h₀, Matrix.transpose_one, one_mul, mul_one] at h
  have hz : Aᵀ * B + B * A = 0 := h.unique (hasDerivAt_const (0 : ℝ) B)
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change Aᵀ * B = B * (-A)
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_left hz

/-- On a connected Lie group, a smooth matrix homomorphism with differential
skew-adjoint for a nondegenerate form preserves that form and has determinant one.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem matrixGroupHom_preserves_form_and_det_of_skewAdjoint
    [FiniteDimensional ℝ E] [ConnectedSpace G]
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (B : M) (hB : B.det ≠ 0)
    (hD : ∀ X, matrixGroupLieDifferential f hf X ∈ skewAdjointMatricesLieSubalgebra B) :
    ∀ g : G, (f g : M)ᵀ * B * (f g : M) = B ∧ (f g : M).det = 1 := by
  let D := matrixGroupLieDifferential f hf
  have hexp (X : GroupLieAlgebra I G) :
      (f (lieGroupExp (I := I) X) : M) = NormedSpace.exp (D X) := by
    rw [lieGroupExp_naturality f hf, units_val_lieGroupExp]
    rfl
  have hform (X : GroupLieAlgebra I G) :
      (NormedSpace.exp (D X))ᵀ * B * NormedSpace.exp (D X) = B := by
    have h := hD X
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
    change (D X)ᵀ * B = B * -(D X) at h
    have hc : SemiconjBy B (D X) (-(D X)ᵀ) := by
      change B * D X = -(D X)ᵀ * B
      rw [neg_mul, h, mul_neg, neg_neg]
    have hpres := hc.exp_neg_mul_mul_exp_eq_self
    rw [neg_neg, Matrix.exp_transpose] at hpres
    exact hpres
  let S : Subgroup G := {
    carrier := {g | (f g : M)ᵀ * B * (f g : M) = B ∧ (f g : M).det = 1}
    one_mem' := by simp
    mul_mem' := by
      intro g k hg hk
      have hg' : (f g : M)ᵀ * B * (f g : M) = B := hg.1
      have hk' : (f k : M)ᵀ * B * (f k : M) = B := hk.1
      change ((f (g * k) : M)ᵀ * B * (f (g * k) : M) = B) ∧
        (f (g * k) : M).det = 1
      simp only [map_mul, Units.val_mul, transpose_mul, det_mul, hg.2, hk.2, mul_one,
        and_true]
      calc
        _ = (f k : M)ᵀ * ((f g : M)ᵀ * B * (f g : M)) * (f k : M) := by
          simp only [Matrix.mul_assoc]
        _ = B := by rw [hg', hk']
    inv_mem' := by
      intro g hg
      let U : M := f g
      let V : M := ↑((f g)⁻¹)
      have hUV : U * V = 1 := Units.mul_inv (f g)
      have hVU : Vᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
      have hgg : Uᵀ * B * U = B := hg.1
      have hV : V.det = 1 := by
        have h := congrArg Matrix.det hUV
        rw [Matrix.det_mul, show U.det = 1 from hg.2, _root_.one_mul, Matrix.det_one] at h
        exact h
      change (f g⁻¹ : M)ᵀ * B * (f g⁻¹ : M) = B ∧ (f g⁻¹ : M).det = 1
      rw [map_inv]
      refine ⟨?_, hV⟩
      change Vᵀ * B * V = B
      calc
        _ = Vᵀ * (Uᵀ * B * U) * V := by rw [hgg]
        _ = (Vᵀ * Uᵀ) * B * (U * V) := by simp only [Matrix.mul_assoc]
        _ = B := by rw [hUV, hVU, Matrix.one_mul, Matrix.mul_one] }
  have hS : S = ⊤ := by
    apply LieGroups.subgroup_eq_top_of_lieExp_mem (I := I)
    intro X
    rw [← lieGroupExp_eq_lieExp]
    change (f (lieGroupExp (I := I) X) : M)ᵀ * B * (f (lieGroupExp (I := I) X) : M) = B ∧
      (f (lieGroupExp (I := I) X) : M).det = 1
    rw [hexp]
    refine ⟨hform X, ?_⟩
    let Y : GroupLieAlgebra I G := (1 / 2 : ℝ) • X
    have hYY : Y + Y = X := by
      change (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • X = X
      rw [← add_smul]
      norm_num
    have hadd : NormedSpace.exp (D X) = NormedSpace.exp (D Y) * NormedSpace.exp (D Y) := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (D Y)), ← map_add, hYY]
    have h := congrArg Matrix.det (hform Y)
    simp only [Matrix.det_mul, Matrix.det_transpose] at h ⊢
    rw [hadd, Matrix.det_mul]
    apply mul_left_cancel₀ hB
    simpa only [mul_one, mul_left_comm, mul_comm, mul_assoc] using h
  intro g
  have h : g ∈ S := by rw [hS]; exact Subgroup.mem_top g
  exact h

/-- On a connected Lie group the negative-transpose identity for the
matrix differential implies the inverse-transpose identity for the
matrix homomorphism.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem matrixGroupHom_inverseTranspose_of_differential
    [FiniteDimensional ℝ E] [ConnectedSpace G]
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (θ : G →* G) (hθ : ContMDiff I I ∞ θ)
    (hD : ∀ X, matrixGroupLieDifferential f hf
      (LieGroups.homLieDifferential (I := I) (J := I) θ X) =
        -(matrixGroupLieDifferential f hf X)ᵀ) :
    ∀ g, (f (θ g) : M) = (↑((f g)⁻¹) : M)ᵀ := by
  let it (u : Mˣ) : Mˣ :=
    { val := (↑(u⁻¹) : M)ᵀ
      inv := (u : M)ᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  let t : Mˣ →* Mˣ :=
    { toFun := it
      map_one' := by
        apply Units.ext
        change (↑((1 : Mˣ)⁻¹) : M)ᵀ = 1
        rw [inv_one, Units.val_one, Matrix.transpose_one]
      map_mul' := fun a b ↦ by
        apply Units.ext
        change (↑((a * b)⁻¹) : M)ᵀ = (↑(a⁻¹) : M)ᵀ * (↑(b⁻¹) : M)ᵀ
        rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul] }
  let D := matrixGroupLieDifferential f hf
  have hexp (X : GroupLieAlgebra I G) :
      (f (lieGroupExp (I := I) X) : M) = NormedSpace.exp (D X) := by
    rw [lieGroupExp_naturality f hf, units_val_lieGroupExp]
    rfl
  have he : f.comp θ = t.comp f := by
    apply MonoidHom.eq_of_eqOn_dense (LieGroups.closure_range_lieExp_eq_top (I := I))
    rintro _ ⟨X, rfl⟩
    apply Units.ext
    rw [← lieGroupExp_eq_lieExp]
    change (f (θ (lieGroupExp (I := I) X)) : M) =
      (↑((f (lieGroupExp (I := I) X))⁻¹) : M)ᵀ
    rw [lieGroupExp_naturality θ hθ, hexp]
    change NormedSpace.exp (matrixGroupLieDifferential f hf
      (LieGroups.homLieDifferential (I := I) (J := I) θ X)) =
        (↑((f (lieGroupExp (I := I) X))⁻¹) : M)ᵀ
    rw [hD, ← map_inv, ← lieGroupExp_neg, hexp, map_neg, ← Matrix.transpose_neg,
      Matrix.exp_transpose]
  intro g
  exact congrArg (fun F : G →* Mˣ ↦ (F g : M)) he

end Langlands.RealCoveringGroups
