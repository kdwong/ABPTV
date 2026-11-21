import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# The matrix exponential and the symplectic Lie algebra

An exponential line preserves the standard alternating form precisely
when its generator is skew-adjoint for that form. The resulting Lie
algebra has the usual block description.
-/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "SMat" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

local instance : CompleteSpace SMat := FiniteDimensional.complete ℝ _
local instance : NormedAlgebra ℚ SMat := NormedAlgebra.restrictScalars ℚ ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- A matrix is symplectic infinitesimally precisely when its exponential
line consists of symplectic matrices.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem mem_symplecticLie_iff_exp_smul_mem (X : SMat) :
    X ∈ 𝔰𝔭 ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ symplecticGroup ι ℝ := by
  change (X ∈ skewAdjointMatricesLieSubalgebra (J ι ℝ)) ↔ _
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change Xᵀ * J ι ℝ = J ι ℝ * (-X) ↔ _
  constructor
  · intro h t
    have hs : SemiconjBy (J ι ℝ) X (-Xᵀ) := by
      change J ι ℝ * X = (-Xᵀ) * J ι ℝ
      rw [neg_mul, h, mul_neg, neg_neg]
    apply SymplecticGroup.mem_iff'.mpr
    rw [← Matrix.exp_transpose]
    have he := (hs.smul_right t).exp_neg_mul_mul_exp_eq_self
    simpa only [smul_neg, neg_neg, ← transpose_smul] using he
  · intro h
    let T : SMat →L[ℝ] SMat :=
      (Matrix.transposeLinearEquiv (ι ⊕ ι) (ι ⊕ ι) ℝ ℝ).toLinearMap.toContinuousLinearMap
    have hX := hasDerivAt_exp_smul_const X (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hX
    have hT := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hX
    have hd := (hT.mul_const (J ι ℝ)).mul hX
    have he : (fun t : ℝ ↦ (NormedSpace.exp (t • X))ᵀ * J ι ℝ *
        NormedSpace.exp (t • X)) = fun _ : ℝ ↦ J ι ℝ :=
      funext fun t ↦ SymplecticGroup.mem_iff'.mp (h t)
    have hd' := hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq he.symm)
    have h0 := hd'.unique (hasDerivAt_const (0 : ℝ) (J ι ℝ))
    rw [mul_neg]
    apply add_eq_zero_iff_eq_neg.mp
    simpa [T, NormedSpace.exp_zero, add_comm] using h0

/-- The diagonal blocks of an infinitesimal symplectic matrix are negative
transposes of each other, and both off-diagonal blocks are symmetric.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem fromBlocks_mem_symplecticLie_iff (A B C D : Matrix ι ι ℝ) :
    fromBlocks A B C D ∈ 𝔰𝔭 ↔ D = -Aᵀ ∧ Bᵀ = B ∧ Cᵀ = C := by
  change fromBlocks A B C D ∈ skewAdjointMatricesLieSubalgebra (J ι ℝ) ↔ _
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (fromBlocks A B C D)ᵀ * J ι ℝ = J ι ℝ * -(fromBlocks A B C D) ↔ _
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply,
    zero_mul, mul_zero, mul_one, one_mul, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
    fromBlocks_inj, neg_inj]
  constructor
  · rintro ⟨hC, hD, _, hB⟩
    exact ⟨hD.symm, hB, hC⟩
  · rintro ⟨rfl, hB, hC⟩
    exact ⟨hC, rfl, by simp, hB⟩

/-- Every element of the symplectic Lie algebra gives a continuous
one-parameter subgroup of the actual matrix group.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_symplectic_exponentialHom (X : SMat) (hX : X ∈ 𝔰𝔭) :
    ∃ r : Multiplicative ℝ →* symplecticGroup ι ℝ,
      Continuous (fun t : ℝ ↦ r (Multiplicative.ofAdd t)) ∧
      ∀ t : ℝ, (r (Multiplicative.ofAdd t) : SMat) = NormedSpace.exp (t • X) := by
  let r : Multiplicative ℝ →* symplecticGroup ι ℝ :=
    { toFun := fun t ↦ ⟨NormedSpace.exp (t.toAdd • X), (mem_symplecticLie_iff_exp_smul_mem X).mp hX _⟩
      map_one' := by
        apply Subtype.ext
        change NormedSpace.exp ((0 : ℝ) • X) = 1
        rw [zero_smul, NormedSpace.exp_zero]
      map_mul' := fun t s ↦ by
        apply Subtype.ext
        change NormedSpace.exp ((t.toAdd + s.toAdd) • X) =
          NormedSpace.exp (t.toAdd • X) * NormedSpace.exp (s.toAdd • X)
        rw [add_smul]
        exact NormedSpace.exp_add_of_commute
          (Commute.smul_right (Commute.smul_left (Commute.refl X) _) _) }
  refine ⟨r, ?_, fun _ ↦ rfl⟩
  apply continuous_induced_rng.mpr
  change Continuous (fun t : ℝ ↦ NormedSpace.exp (t • X))
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

set_option backward.isDefEq.respectTransparency false in
/-- If a matrix exponential line is diagonal, its generator is diagonal.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem isDiag_of_exp_smul_isDiag (X : SMat)
    (h : ∀ t : ℝ, (NormedSpace.exp (t • X)).IsDiag) : X.IsDiag := by
  intro i j hij
  let L : SMat →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hX := hasDerivAt_exp_smul_const X (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hX
  have hd := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hX
  have he : (L : SMat → ℝ) ∘ (fun t : ℝ ↦ NormedSpace.exp (t • X)) = fun _ : ℝ ↦ 0 :=
    funext fun t ↦ h t hij
  have hd' := hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq he.symm)
  exact hd'.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

attribute [local instance] LieRing.ofAssociativeRing in
/-- A Cartan whose exponential lines are diagonal is identified with the
full diagonal symplectic Lie algebra.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem mem_cartan_iff_symplecticLieEquiv_isDiag
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (d : L ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (h : ∀ X ∈ a, ∀ t : ℝ, (NormedSpace.exp (t • (d X : SMat))).IsDiag) (X : L) :
    X ∈ a ↔ (d X : SMat).IsDiag := by
  have hd (Y : L) (hY : Y ∈ a) : (d Y : SMat).IsDiag :=
    isDiag_of_exp_smul_isDiag _ (h Y hY)
  refine ⟨hd X, fun hX ↦ ?_⟩
  have hnorm : a.normalizer = a := LieSubalgebra.IsCartanSubalgebra.self_normalizing
  rw [← hnorm, a.mem_normalizer_iff]
  intro Y hY
  have hc : Commute (d X : SMat) (d Y : SMat) := by
    rw [← hX.diagonal_diag, ← (hd Y hY).diagonal_diag]
    exact commute_diagonal _ _
  have he : (d ⁅X, Y⁆ : SMat) = 0 := by
    rw [d.map_lie]
    change (d X : SMat) * (d Y : SMat) - (d Y : SMat) * (d X : SMat) = 0
    rw [hc.eq, sub_self]
  have hz : ⁅X, Y⁆ = 0 := by
    apply d.injective
    rw [map_zero]
    exact Subtype.ext he
  rw [hz]
  exact a.zero_mem

end Langlands.RealCoveringGroups
