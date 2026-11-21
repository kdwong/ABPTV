import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalCayleyChart
import Mathlib.Topology.Separation.Connected

/-! # Compact projection in split orthogonal coordinates -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

local notation "O[" X "]" => (Matrix.specialOrthogonalGroup X ℝ : Type _)
local notation "𝔬[" X "]" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so X ℝ)
set_option quotPrecheck false in
local notation "I₀" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[T]) 𝓘(ℝ, ↥𝔬[J])
local notation "M" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "B" => LieAlgebra.Orthogonal.indefiniteDiagonal T J ℝ

/-- Preserving both forms forces the two signature summands to be invariant. -/
theorem orthogonalMatrix_blockDiagonal_of_preserves_both (g : Mˣ)
    (hform : (g : M)ᵀ * B * (g : M) = B) (hunit : (g : M)ᵀ * (g : M) = 1) :
    (g : M) = Matrix.fromBlocks (g : M).toBlocks₁₁ 0 0 (g : M).toBlocks₂₂ := by
  have ht : (g : M)ᵀ = (↑g⁻¹ : M) := by
    calc
      (g : M)ᵀ = (g : M)ᵀ * ((g : M) * (↑g⁻¹ : M)) := by rw [Units.mul_inv, mul_one]
      _ = (↑g⁻¹ : M) := by rw [← mul_assoc, hunit, one_mul]
  have hi : (g : M) * (g : M)ᵀ = 1 := by rw [ht, Units.mul_inv]
  have hc : B * (g : M) = (g : M) * B := by
    calc
      B * (g : M) = ((g : M) * (g : M)ᵀ) * (B * (g : M)) := by rw [hi, one_mul]
      _ = (g : M) * ((g : M)ᵀ * B * (g : M)) := by simp only [mul_assoc]
      _ = (g : M) * B := by rw [hform]
  have h12 (i : T) (j : J) : (g : M) (.inl i) (.inr j) = 0 := by
    have he := congrArg (fun m : M ↦ m (.inl i) (.inr j)) hc
    simp [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    linarith
  have h21 (i : J) (j : T) : (g : M) (.inr i) (.inl j) = 0 := by
    have he := congrArg (fun m : M ↦ m (.inr i) (.inl j)) hc
    simp [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    linarith
  ext (i | i) (j | j)
  · rfl
  · exact h12 i j
  · exact h21 i j
  · rfl

private theorem determinant_eq_one_of_connected {K U : Type*} [One K] [TopologicalSpace K]
    [ConnectedSpace K] [Fintype U] [DecidableEq U]
    (f : K → Matrix U U ℝ) (hf : Continuous f) (h₁ : f 1 = 1)
    (horth : ∀ k, (f k)ᵀ * f k = 1) (k : K) :
    (f k).det = 1 := by
  let d (x : K) := (f x).det
  have hs (x : K) : d x * d x = 1 := by
    simpa only [d, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det (horth x)
  have hpair (x : K) : d x ∈ ({1, -1} : Set ℝ) := by
    have hm : (d x - 1) * (d x + 1) = 0 := by nlinarith only [hs x]
    rcases mul_eq_zero.mp hm with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Set.mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_left h))
  have hfinite : (Set.range d).Finite := ((Set.finite_singleton (-1 : ℝ)).insert 1).subset
    (by rintro _ ⟨x, rfl⟩; exact hpair x)
  have hpre : IsPreconnected (Set.range d) := isPreconnected_range hf.matrix_det
  have h1 : d 1 = 1 := by simp [d, h₁]
  by_contra hne
  exact hfinite.not_infinite (hpre.infinite_of_nontrivial
    ⟨d k, Set.mem_range_self k, 1, ⟨1, h1⟩, hne⟩)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A smooth homomorphism from a connected group whose matrices preserve
both the signature form and the Euclidean form has a smooth compact
projection to the two special orthogonal groups.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalCompactProductProjection
    {E H K : Type*} [Group K] [TopologicalSpace K] [ConnectedSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
    (f : K →* Mˣ) (hf : ContMDiff I 𝓘(ℝ, M) ∞ f)
    (hform : ∀ g, (f g : M)ᵀ * B * (f g : M) = B)
    (hunit : ∀ g, (f g : M)ᵀ * (f g : M) = 1) :
    ∃ c : K →* (O[T] × O[J]), ContMDiff I I₀ ∞ c ∧
      ∀ g, (f g : M) = orthogonalProductBlockMatrix (c g) := by
  classical
  let p (g : K) := (f g : M).toBlocks₁₁
  let q (g : K) := (f g : M).toBlocks₂₂
  have hb (g : K) : (f g : M) = Matrix.fromBlocks (p g) 0 0 (q g) :=
    orthogonalMatrix_blockDiagonal_of_preserves_both (f g) (hform g) (hunit g)
  have ho (g : K) : (p g)ᵀ * p g = 1 ∧ (q g)ᵀ * q g = 1 := by
    have h := hunit g
    rw [hb g, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at h
    obtain ⟨hp, _, _, hq⟩ := Matrix.fromBlocks_inj.mp h
    simpa using And.intro hp hq
  have hentry (i j : T ⊕ J) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g ↦ (f g : M) i j) :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contMDiff.comp
      (Units.contMDiff_val.comp hf)
  have hp : Continuous p := continuous_matrix fun i j ↦ (hentry (.inl i) (.inl j)).continuous
  have hq : Continuous q := continuous_matrix fun i j ↦ (hentry (.inr i) (.inr j)).continuous
  have hp1 : p 1 = 1 := by
    ext i j
    simp [p, Matrix.toBlocks₁₁, Matrix.one_apply]
  have hq1 : q 1 = 1 := by
    ext i j
    simp [q, Matrix.toBlocks₂₂, Matrix.one_apply]
  let c₀ (g : K) : O[T] × O[J] :=
    (⟨p g, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' _ ℝ).mpr (ho g).1,
        determinant_eq_one_of_connected p hp hp1 (fun x ↦ (ho x).1) g⟩⟩,
     ⟨q g, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' _ ℝ).mpr (ho g).2,
        determinant_eq_one_of_connected q hq hq1 (fun x ↦ (ho x).2) g⟩⟩)
  have hc (g : K) : (f g : M) = orthogonalProductBlockMatrix (c₀ g) := hb g
  have mul_blocks (u v : O[T] × O[J]) :
      orthogonalProductBlockMatrix (u * v) =
        orthogonalProductBlockMatrix u * orthogonalProductBlockMatrix v := by
    simp [orthogonalProductBlockMatrix, Matrix.fromBlocks_multiply]
  let c : K →* (O[T] × O[J]) :=
    { toFun := c₀
      map_one' := by
        apply orthogonalProductBlockMatrix_injective
        rw [← hc, map_one]
        simp [orthogonalProductBlockMatrix, Matrix.fromBlocks_one]
      map_mul' := fun g h ↦ by
        apply orthogonalProductBlockMatrix_injective
        rw [mul_blocks, ← hc, ← hc, ← hc, map_mul, Units.val_mul] }
  refine ⟨c, ?_, hc⟩
  exact (contMDiff_into_specialOrthogonalCayley_of_entries (J := T)
    (fun g ↦ (c g).1) (fun i j ↦ hentry (.inl i) (.inl j))).prodMk
    (contMDiff_into_specialOrthogonalCayley_of_entries (J := J)
      (fun g ↦ (c g).2) (fun i j ↦ hentry (.inr i) (.inr j)))

end Langlands.RealCoveringGroups
