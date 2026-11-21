import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitNormalizer

/-! # The even signed Weyl quotient of the equal orthogonal product

The home node is `unitary_shimura.orthogonal_product_split_diagonal`.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "O" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "N" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
local notation "D" => evenSignedPermutation (ι := J)
local notation "W" => orthogonalProductSplitWeylAction (Function.Embedding.refl J)

/-- Exchanging the two equal orthogonal factors preserves the split normalizer.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
def typeD_splitNormalizer_exchange : N ≃* N := by
  let f : N → N := fun g ↦ ⟨(g.val.2, g.val.1), by
    obtain ⟨σ, d, c, h₁, h₂⟩ :=
      (orthogonalProduct_mem_splitNormalizer_iff (Function.Embedding.refl J) g.val).mp g.property
    exact (orthogonalProduct_mem_splitNormalizer_iff _ _).mpr ⟨σ, c, d, h₂, h₁⟩⟩
  exact
    { toFun := f
      invFun := f
      left_inv := fun g ↦ Subtype.ext rfl
      right_inv := fun g ↦ Subtype.ext rfl
      map_mul' := fun g h ↦ Subtype.ext rfl }

/-- Factor exchange fixes the signed Weyl action on the split directions.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem typeD_splitWeylAction_exchange (g : N) :
    W (typeD_splitNormalizer_exchange g) = W g := by
  obtain ⟨σ, d, c, h₁, h₂⟩ :=
    (orthogonalProduct_mem_splitNormalizer_iff (Function.Embedding.refl J) g.val).mp g.property
  rw [orthogonalProductSplitWeylAction_eq_of_signedColumns _ g σ d c h₁ h₂,
    orthogonalProductSplitWeylAction_eq_of_signedColumns _ (typeD_splitNormalizer_exchange g)
      σ c d h₂ h₁]
  congr 1
  funext j
  exact mul_comm _ _

private theorem sign_square_real (d : ℤˣ) : ((d : ℤ) : ℝ) * ((d : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or d with h | h <;> norm_num [h]

private theorem signedColumns_det (σ : Equiv.Perm J) (d : J → ℤˣ) (A : Matrix J J ℝ)
    (hA : ∀ i j, A i j = if i = σ j then ((d j : ℤ) : ℝ) else 0) :
    A.det = ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℝ) * ∏ j, ((d j : ℤ) : ℝ) := by
  classical
  let P := σ⁻¹.permMatrix ℝ
  have hP (i j : J) : P i j = if i = σ j then 1 else 0 := by
    have ht : P = (σ.permMatrix ℝ)ᵀ := (Matrix.transpose_permMatrix σ).symm
    rw [ht, Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    simp [eq_comm]
  have he : A = P * Matrix.diagonal (fun j ↦ ((d j : ℤ) : ℝ)) := by
    ext i j
    rw [hA, Matrix.mul_diagonal, hP]
    split_ifs <;> simp
  rw [he, Matrix.det_mul, Matrix.det_diagonal]
  exact congrArg (· * ∏ j, ((d j : ℤ) : ℝ)) (Matrix.det_permutation (R := ℝ) σ⁻¹)

/-- Equal-dimensional determinant-one orthogonal factors contribute an
even sign pattern to their action on the split directions.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem typeD_splitWeylAction_even (g : N) : W g ∈ D := by
  obtain ⟨σ, d, c, h₁, h₂⟩ :=
    (orthogonalProduct_mem_splitNormalizer_iff (Function.Embedding.refl J) g.val).mp g.property
  have hP := signedColumns_det σ d g.val.1.val h₁
  have hQ := signedColumns_det σ c g.val.2.val h₂
  rw [(Matrix.mem_specialOrthogonalGroup_iff.mp g.val.1.property).2] at hP
  rw [(Matrix.mem_specialOrthogonalGroup_iff.mp g.val.2.property).2] at hQ
  have hdc : (∏ j, ((d j : ℤ) : ℝ) * ((c j : ℤ) : ℝ)) = 1 := by
    have h := congrArg₂ (· * ·) hP hQ
    rw [one_mul, mul_mul_mul_comm, sign_square_real, one_mul, ← Finset.prod_mul_distrib] at h
    exact h.symm
  have hperm := (Function.Bijective.prod_comp σ.symm.bijective
    (fun j ↦ ((d j : ℤ) : ℝ) * ((c j : ℤ) : ℝ))).trans hdc
  change totalCoordinateSign (W g) = 1
  rw [orthogonalProductSplitWeylAction_eq_of_signedColumns _ g σ d c h₁ h₂]
  change (∏ j, (((d (σ.symm j) * c (σ.symm j) : ℤˣ) : ℤ) : ℂ)) = 1
  have hcast (z : ℤ) : algebraMap ℝ ℂ (z : ℝ) = (z : ℂ) := Complex.ofReal_intCast z
  simpa only [map_prod, map_mul, hcast, map_one, Units.val_mul, Int.cast_mul]
    using congrArg (algebraMap ℝ ℂ) hperm

/-- The action of the equal orthogonal product takes values in the
even signed permutation group.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
def typeD_splitWeylAction : N →* D :=
  (W).codRestrict D typeD_splitWeylAction_even

/-- Every even signed permutation is realized in the compact
normalizer of the equal orthogonal product.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem typeD_splitWeylAction_surjective [Nonempty J] :
    Function.Surjective (typeD_splitWeylAction (J := J)) := by
  classical
  intro w
  let σ := w.val.right
  let a (j : J) := w.val.left (σ j)
  have haC : (∏ j, ((a j : ℤ) : ℂ)) = 1 := by
    change (∏ j, (((w.val.left (σ j)) : ℤ) : ℂ)) = 1
    exact (Function.Bijective.prod_comp σ.bijective
      (fun j ↦ ((w.val.left j : ℤ) : ℂ))).trans w.property
  have haR : (∏ j, ((a j : ℤ) : ℝ)) = 1 := by
    apply Complex.ofReal_injective
    change algebraMap ℝ ℂ (∏ j, ((a j : ℤ) : ℝ)) = algebraMap ℝ ℂ 1
    have hcast (z : ℤ) : algebraMap ℝ ℂ (z : ℝ) = (z : ℂ) := Complex.ofReal_intCast z
    simpa only [map_prod, hcast, map_one] using haC
  let B := Matrix.diagonal (fun j ↦ ((a j : ℤ) : ℝ))
  have hB : B * Bᵀ = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact sign_square_real (a j)
  let A : O := ⟨B, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff J ℝ).mpr hB, Matrix.det_diagonal.trans haR⟩⟩
  obtain ⟨P, d, hP, hd⟩ := exists_specialOrthogonal_signedPermutation σ
  let g : O := ⟨P, hP⟩
  let h : O := g * A
  have hh (i j : J) : h.val i j = if i = σ j then (((d j * a j : ℤˣ) : ℤ) : ℝ) else 0 := by
    change (P * B) i j = _
    rw [Matrix.mul_diagonal, hd]
    split_ifs <;> simp [Units.val_mul, Int.cast_mul]
  let r : N := ⟨(g,h),
    (orthogonalProduct_mem_splitNormalizer_iff _ _).mpr ⟨σ, d, fun j ↦ d j * a j, hd, hh⟩⟩
  refine ⟨r, Subtype.ext ?_⟩
  change W r = w.val
  rw [orthogonalProductSplitWeylAction_eq_of_signedColumns _ r σ d (fun j ↦ d j * a j) hd hh]
  apply SemidirectProduct.ext
  · funext j
    change d (σ.symm j) * (d (σ.symm j) * a (σ.symm j)) = w.val.left j
    have hd' : d (σ.symm j) * d (σ.symm j) = 1 := by
      rcases Int.units_eq_one_or (d (σ.symm j)) with h₁ | h₁ <;> simp [h₁]
    rw [← mul_assoc, hd', one_mul]
    exact congrArg w.val.left (σ.apply_symm_apply j)
  · rfl

/-- The quotient of the compact normalizer by the kernel of its
split-coordinate action is the even signed permutation group.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
def typeD_splitWeylEquiv [Nonempty J] :
    N ⧸ (typeD_splitWeylAction (J := J)).ker ≃* D :=
  QuotientGroup.quotientKerEquivOfSurjective _ typeD_splitWeylAction_surjective

end Langlands.RealCoveringGroups
