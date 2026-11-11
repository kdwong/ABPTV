import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Invariant Hermitian forms for compact matrix representations

This is the averaging argument for the faithful realization of the Cartan
involution in `unitary_shimura.algebraic_cartan_lie_comparison`.
-/

noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

/-- A continuous complex matrix representation of a compact group whose image
is stable under complex conjugation preserves a positive Hermitian form with
real coefficients. The matrix of the form is Hermitian and symmetric. -/
theorem exists_posDef_transpose_eq_invariant_of_compact
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] {n : ℕ}
    (ρ : K →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hρ : Continuous fun k ↦ (ρ k : Matrix (Fin n) (Fin n) ℂ))
    (hconj : ∀ k, ∃ l, (ρ l : Matrix (Fin n) (Fin n) ℂ) =
      (ρ k : Matrix (Fin n) (Fin n) ℂ).map star) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.PosDef ∧ Hᵀ = H ∧
      ∀ k, (ρ k : Matrix (Fin n) (Fin n) ℂ)ᴴ * H * (ρ k : Matrix (Fin n) (Fin n) ℂ) = H := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  let M := Matrix (Fin n) (Fin n) ℂ
  let r (k : K) : M := ρ k⁻¹
  let S (k : K) : M := (r k)ᴴ * r k
  let H : M := ∫ k, S k ∂μ
  let transposeStar : M →L[ℝ] M := LinearMap.toContinuousLinearMap {
    toFun := Matrix.conjTranspose
    map_add' := Matrix.conjTranspose_add
    map_smul' := fun c A ↦ by
      ext i j
      change Complex.conjAe (c • A j i) = c • Complex.conjAe (A j i)
      exact Complex.conjAe.toAlgHom.toLinearMap.map_smul c (A j i) }
  have hcont : Continuous r := hρ.comp continuous_inv
  have hS : Continuous S := (transposeStar.continuous.comp hcont).mul hcont
  have hSI := hS.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace S)
  have hHerm : H.IsHermitian := by
    change transposeStar H = H
    have hE : (∫ k, transposeStar (S k) ∂μ) = transposeStar H :=
      transposeStar.integral_comp_comm hSI
    rw [← hE]
    apply integral_congr_ae
    filter_upwards [] with k
    exact Matrix.isHermitian_conjTranspose_mul_self (r k)
  have hSpos (k : K) : (S k).PosDef := by
    have hi : Function.Injective (r k).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr (ρ k⁻¹).isUnit
    simpa only [S, mul_one] using (Matrix.PosDef.one : (1 : M).PosDef).conjTranspose_mul_mul_same hi
  have hpos : H.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hHerm
    intro v hv
    let Q : M →L[ℂ] ℂ := LinearMap.toContinuousLinearMap {
      toFun := fun A ↦ star v ⬝ᵥ (A *ᵥ v)
      map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl }
    change 0 < Q H
    have hE : (∫ k, Q (S k) ∂μ) = Q H := Q.integral_comp_comm hSI
    rw [← hE]
    have hp (k : K) : 0 < Q (S k) := (hSpos k).dotProduct_mulVec_pos hv
    have hQ : Continuous fun k ↦ Q (S k) := Q.continuous.comp hS
    have hQI : Integrable (fun k ↦ Q (S k)) μ := Q.integrable_comp hSI
    apply Complex.lt_def.mpr
    constructor
    · change 0 < (∫ k, Q (S k) ∂μ).re
      have hRe : (∫ k, (Q (S k)).re ∂μ) = (∫ k, Q (S k) ∂μ).re := integral_re hQI
      rw [← hRe]
      have hR : Continuous fun k ↦ (Q (S k)).re := Complex.continuous_re.comp hQ
      exact integral_pos_of_integrable_nonneg_nonzero hR
        (hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun k ↦ le_of_lt (Complex.lt_def.mp (hp k)).1)
        (ne_of_gt (Complex.lt_def.mp (hp (1 : K))).1)
    · change 0 = (∫ k, Q (S k) ∂μ).im
      have hIm : (∫ k, (Q (S k)).im ∂μ) = (∫ k, Q (S k) ∂μ).im := integral_im hQI
      rw [← hIm]
      have hzero (k : K) : (Q (S k)).im = 0 := (Complex.lt_def.mp (hp k)).2.symm
      simp only [hzero, integral_zero]
  have hinv (k : K) : (ρ k : M)ᴴ * H * (ρ k : M) = H := by
    let A : M := ρ k
    let L : M →L[ℂ] M := ((ContinuousLinearMap.mul ℂ M).flip A).comp
      ((ContinuousLinearMap.mul ℂ M) Aᴴ)
    change L H = H
    have hE : (∫ k, L (S k) ∂μ) = L H := L.integral_comp_comm hSI
    rw [← hE]
    have hshift (g : K) : L (S g) = S (k⁻¹ * g) := by
      have hr : r (k⁻¹ * g) = r g * A := by
        change (↑(ρ ((k⁻¹ * g)⁻¹)) : M) = (↑(ρ g⁻¹) : M) * (↑(ρ k) : M)
        rw [_root_.mul_inv_rev, inv_inv, map_mul]
        rfl
      change Aᴴ * ((r g)ᴴ * r g) * A = (r (k⁻¹ * g))ᴴ * r (k⁻¹ * g)
      rw [hr, Matrix.conjTranspose_mul]
      rw [← _root_.mul_assoc Aᴴ (r g)ᴴ (r g), _root_.mul_assoc (Aᴴ * (r g)ᴴ) (r g) A]
    simp only [hshift, integral_mul_left_eq_self]
    rfl
  refine ⟨H + Hᵀ, hpos.add hpos.transpose, ?_, fun k ↦ ?_⟩
  · rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have ht : (ρ k : M)ᴴ * Hᵀ * (ρ k : M) = Hᵀ := by
    obtain ⟨l, hl⟩ := hconj k
    have h₁ : (ρ l : M)ᵀ = (ρ k : M)ᴴ := by
      rw [hl]
      rfl
    have h₂ : ((ρ l : M)ᴴ)ᵀ = (ρ k : M) := by
      rw [hl]
      ext i j
      simp
    have h := congrArg Matrix.transpose (hinv l)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, h₁, h₂, ← Matrix.mul_assoc] at h
    exact h
  rw [Matrix.mul_add, Matrix.add_mul, hinv, ht]

end Langlands.RealCoveringGroups
