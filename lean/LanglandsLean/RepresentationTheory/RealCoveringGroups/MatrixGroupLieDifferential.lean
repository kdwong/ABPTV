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

local instance matrixGroupLieDifferentialSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The differential of a smooth matrix representation, valued in
the matrix Lie algebra using the tangent equivalence for the units.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def matrixGroupLieDifferential (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f) :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ M :=
  LieGroups.unitsLieAlgebraEquiv.toLieHom.comp (LieGroups.homLieHom f hf)

set_option backward.isDefEq.respectTransparency false in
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

set_option backward.isDefEq.respectTransparency false in
/-- The matrix Lie differential is the derivative along an exponential line. -/
theorem matrixGroupLieDifferential_curve (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (X : GroupLieAlgebra I G) :
    HasDerivAt (fun t : ℝ ↦ (f (lieGroupExp (I := I) (t • X)) : M))
      (matrixGroupLieDifferential f hf X) 0 := by
  let γ : ℝ → G := fun t ↦ lieGroupExp (I := I) (t • X)
  let m : G → M := fun g ↦ (f g : M)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := contMDiff_lieGroupExp_smul X
  have hγ₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hm : ContMDiff I Iₘ ∞ m := Units.contMDiff_val.comp hf
  have hc := hm.comp hγ
  have hd := (mdifferentiableAt_iff_differentiableAt.mp
    (hc.mdifferentiableAt (x := (0 : ℝ)) (by simp))).hasFDerivAt.hasDerivAt
  have h := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := Iₘ)
    (x := (0 : ℝ)) (f := γ) (g := m) (hm.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp)) hγ₀ (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) Iₘ (m ∘ γ) 0 (1 : ℝ) =
    mfderiv I Iₘ m 1 (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) at h
  rw [show mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X from mfderiv_lieGroupExp_smul_zero X,
    ← matrixGroupLieDifferential_apply f hf] at h
  erw [← mfderiv_eq_fderiv, h] at hd
  exact hd

set_option backward.isDefEq.respectTransparency false in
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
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
