import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Positivity on the original coroots from the original faithful trace

The actual normalized negative root matrix is the transpose of the
actual positive root matrix. The original bracket and ordinary root
equation evaluate the original trace functional on each original
coroot. Faithfulness makes its scalar coefficient strictly positive.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local instance originalCorootTraceRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The original matrix commutator root equation evaluates the actual
trace pairing with the original diagonal sl2 bracket.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem matrix_trace_commutator_coroot
    {n : ℕ} (X E F : Matrix (Fin n) (Fin n) ℝ) (a : ℝ)
    (hXE : X * E - E * X = a • E) :
    Matrix.trace (X * (E * F - F * E)) = a * Matrix.trace (E * F) := by
  have hcycle : Matrix.trace (X * (F * E)) = Matrix.trace ((E * X) * F) := by
    rw [← mul_assoc, Matrix.trace_mul_comm (X * F) E, ← mul_assoc]
  calc
    Matrix.trace (X * (E * F - F * E)) =
        Matrix.trace ((X * E - E * X) * F) := by
      rw [mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub, hcycle]
      simp only [mul_assoc]
    _ = a * Matrix.trace (E * F) := by
      rw [hXE, Matrix.smul_mul, Matrix.trace_smul]
      rfl

/-- The original trace of a nonzero real matrix times its transpose is
strictly positive, by the sum of its original squared entries.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem matrix_trace_mul_transpose_pos
    {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (hne : E ≠ 0) :
    0 < Matrix.trace (E * Eᵀ) := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, E i j ≠ 0 := by
    by_contra! h
    apply hne
    ext i j
    exact h i j
  have htrace : Matrix.trace (E * Eᵀ) = ∑ i, ∑ j, (E i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      pow_two]
  rw [htrace]
  apply Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ sq_nonneg (E i j)))
  refine ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (E i j))
    ⟨j, Finset.mem_univ _, sq_pos_iff.mpr hij⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original faithful Lie representation and original normalized
root vectors give a strictly positive scalar relating the original
trace-coroot pairing and original root functional.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem trace_coroot_eq_positive_multiple_root
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (D : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ) (hD : Function.Injective D)
    (a : LieSubalgebra ℝ L) (α : a →ₗ[ℝ] ℝ)
    (E F H : L) (hE : E ≠ 0) (hEF : ⁅E, F⁆ = H)
    (htranspose : D F = (D E)ᵀ)
    (hroot : ∀ X : a, ⁅(X : L), E⁆ = α X • E) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : a,
      Matrix.trace (D (X : L) * D H) = c * α X := by
  let c := Matrix.trace (D E * (D E)ᵀ)
  have hDE : D E ≠ 0 := fun hz ↦ hE (hD (hz.trans D.map_zero.symm))
  have hc : 0 < c := matrix_trace_mul_transpose_pos (D E) hDE
  refine ⟨c, hc, ?_⟩
  intro X
  have hbracket : D H = D E * D F - D F * D E := by
    rw [← hEF]
    exact D.map_lie E F
  have hXE : D (X : L) * D E - D E * D (X : L) = α X • D E := by
    have h := D.map_lie (X : L) E
    rw [hroot, map_smul] at h
    exact h.symm
  rw [hbracket, matrix_trace_commutator_coroot _ _ _ _ hXE, htranspose]
  exact mul_comm _ _

set_option backward.isDefEq.respectTransparency false in
/-- The original positive Cartan direction gives the original trace
functional, strictly positive on every selected original coroot.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_positive_coroot_trace_functional
    {L Φ : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (D : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ) (hD : Function.Injective D)
    (a : LieSubalgebra ℝ L) (α : Φ → a →ₗ[ℝ] ℝ)
    (E F : Φ → L) (H : Φ → a)
    (hE : ∀ i, E i ≠ 0) (hEF : ∀ i, ⁅E i, F i⁆ = (H i : L))
    (htranspose : ∀ i, D (F i) = (D (E i))ᵀ)
    (hroot : ∀ i (X : a), ⁅(X : L), E i⁆ = α i X • E i)
    (H₀ : a) (hpositive : ∀ i, 0 < α i H₀) :
    ∃ q : a →ₗ[ℝ] ℝ,
      (∀ X : a, q X = Matrix.trace (D (H₀ : L) * D (X : L))) ∧
      ∀ i, 0 < q (H i) := by
  let q : a →ₗ[ℝ] ℝ := {
    toFun := fun X ↦ Matrix.trace (D (H₀ : L) * D (X : L))
    map_add' := fun X Y ↦ by
      change Matrix.trace (D (H₀ : L) * D ((X : L) + (Y : L))) =
        Matrix.trace (D (H₀ : L) * D (X : L)) +
          Matrix.trace (D (H₀ : L) * D (Y : L))
      rw [map_add, mul_add, Matrix.trace_add]
    map_smul' := fun t X ↦ by
      change Matrix.trace (D (H₀ : L) * D (t • (X : L))) =
        t • Matrix.trace (D (H₀ : L) * D (X : L))
      rw [map_smul, Matrix.mul_smul, Matrix.trace_smul]
    }
  refine ⟨q, fun _ ↦ rfl, ?_⟩
  intro i
  obtain ⟨c, hc, htrace⟩ := trace_coroot_eq_positive_multiple_root
    D hD a (α i) (E i) (F i) (H i) (hE i) (hEF i) (htranspose i) (hroot i)
  change 0 < Matrix.trace (D (H₀ : L) * D (H i : L))
  rw [htrace H₀]
  exact mul_pos hc (hpositive i)

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse-transpose differential and original normalized
root involution identity derive the transpose relation for the actual
positive and negative root matrices.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem matrixLieDifferential_normalized_root_pair
    {G EG : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    {n : ℕ} (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    (R : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R)
    (hRθ : ∀ g, (R (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((R g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hφ : ∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hs hi (φ X)) :
    let D := (LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin n) (Fin n) ℝ)).toLieHom.comp
      (LieGroups.homLieHom R hR)
    D (φ sl2F) = (D (φ sl2E))ᵀ := by
  let D := (LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin n) (Fin n) ℝ)).toLieHom.comp
    (LieGroups.homLieHom R hR)
  have h := matrixLieDifferential_neg_transpose θ hs R hR hRθ (φ sl2E)
  have hτ : mulAutDifferential θ hs hi (φ sl2E) = -φ sl2F := by
    rw [← hφ sl2E, sl2NegativeTranspose_E, map_neg]
  change D (mulAutDifferential θ hs hi (φ sl2E)) = -(D (φ sl2E))ᵀ at h
  rw [hτ, map_neg] at h
  exact neg_injective h

end Langlands.RealCoveringGroups
