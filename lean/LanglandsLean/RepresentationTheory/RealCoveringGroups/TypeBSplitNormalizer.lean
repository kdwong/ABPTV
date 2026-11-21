import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitNormalizer

/-! # The signed Weyl quotient with one additional orthogonal coordinate

The home node is `unitary_shimura.orthogonal_product_split_diagonal`.
-/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "O[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type _)
private def sharedCoordinates (J : Type*) : J ↪ Unit ⊕ J :=
  ⟨Sum.inr, Sum.inr_injective⟩

local notation "e" => (sharedCoordinates J)
local notation "N" => orthogonalProductSplitNormalizer e
local notation "W" => orthogonalProductSplitWeylAction e

/-- Every signed permutation is realized in the compact split
normalizer when the first orthogonal factor has one additional
coordinate. Its sign compensates for the determinant of the shared
block while leaving the split action unchanged.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem typeB_splitWeylAction_surjective [Nonempty J] :
    Function.Surjective (orthogonalProductSplitWeylAction e) := by
  classical
  intro w
  let σ := w.right
  let a (j : J) := w.left (σ j)
  let D := Matrix.diagonal (fun j ↦ ((a j : ℤ) : ℝ))
  have hD : D * Dᵀ = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    change ((a j : ℤ) : ℝ) * ((a j : ℤ) : ℝ) = 1
    rcases Int.units_eq_one_or (a j) with ha | ha <;> norm_num [ha]
  obtain ⟨Q, d, hQ, hd⟩ := exists_specialOrthogonal_signedPermutation σ
  let B := Q * D
  have hB : B * Bᵀ = 1 := by
    have hq := (Matrix.mem_orthogonalGroup_iff J ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
    change (Q * D) * (Q * D)ᵀ = 1
    calc
      (Q * D) * (Q * D)ᵀ = Q * (D * Dᵀ) * Qᵀ := by
        rw [Matrix.transpose_mul, mul_assoc, mul_assoc, mul_assoc]
      _ = 1 := by rw [hD, mul_one, hq]
  have hdet : B.det * B.det = 1 := by
    calc
      B.det * B.det = (B * Bᵀ).det := by simp only [Matrix.det_mul, Matrix.det_transpose]
      _ = 1 := by rw [hB, Matrix.det_one]
  let C : Matrix Unit Unit ℝ := Matrix.diagonal fun _ ↦ B.det
  have hC : C * Cᵀ = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun _ ↦ hdet)
  have hCdet : C.det = B.det := by simp [C]
  let A : Matrix (Unit ⊕ J) (Unit ⊕ J) ℝ := Matrix.fromBlocks C 0 0 B
  have hA : A ∈ Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ := by
    apply Matrix.mem_specialOrthogonalGroup_iff.mpr
    constructor
    · apply (Matrix.mem_orthogonalGroup_iff (Unit ⊕ J) ℝ).mpr
      change Matrix.fromBlocks C 0 0 B * (Matrix.fromBlocks C 0 0 B)ᵀ = 1
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp [hB, hC, Matrix.fromBlocks_one]
    · change (Matrix.fromBlocks C 0 0 B).det = 1
      rw [Matrix.det_fromBlocks_zero₂₁, hCdet, hdet]
  let P : O[Unit ⊕ J] := ⟨A, hA⟩
  let S : O[J] := ⟨Q, hQ⟩
  have hPcol (i : Unit ⊕ J) (j : J) :
      P.val i (e j) = if i = e (σ j) then (((d j * a j : ℤˣ) : ℤ) : ℝ) else 0 := by
    rcases i with u | i
    · simp [P, A, sharedCoordinates]
    · change (Q * D) i j = if Sum.inr i = (Sum.inr (σ j) : Unit ⊕ J)
        then (((d j * a j : ℤˣ) : ℤ) : ℝ) else 0
      rw [Matrix.mul_diagonal, hd]
      simp only [Sum.inr.injEq]
      split_ifs <;> simp [Units.val_mul, Int.cast_mul]
  let g : N := ⟨(P,S),
    (orthogonalProduct_mem_splitNormalizer_iff _ _).mpr ⟨σ, fun j ↦ d j * a j, d, hPcol, hd⟩⟩
  refine ⟨g, ?_⟩
  rw [orthogonalProductSplitWeylAction_eq_of_signedColumns _ g σ _ _ hPcol hd]
  apply SemidirectProduct.ext
  · funext j
    change (d (σ.symm j) * a (σ.symm j)) * d (σ.symm j) = w.left j
    have hs : d (σ.symm j) * d (σ.symm j) = 1 := by
      rcases Int.units_eq_one_or (d (σ.symm j)) with h | h <;> simp [h]
    rw [mul_right_comm, hs, one_mul]
    exact congrArg w.left (σ.apply_symm_apply j)
  · rfl

/-- The centralizer fixes the additional line in the first factor
pointwise and has the same diagonal sign matrix on both of the shared
coordinate spaces.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem typeB_splitWeylAction_kernel_block (g : N)
    (hg : g ∈ (orthogonalProductSplitWeylAction e).ker) :
    g.val.1.val = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 g.val.2.val := by
  classical
  obtain ⟨d, hd, hc⟩ := (orthogonalProductSplitWeylAction_mem_ker_iff e g).mp hg
  let P := g.val.1.val
  let Q := g.val.2.val
  let u : Unit ⊕ J := .inl ()
  have hP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Unit ⊕ J) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.val.1.property).1
  have hentry (j : J) : P (.inr j) u = 0 := by
    have h := congrArg (fun A : Matrix (Unit ⊕ J) (Unit ⊕ J) ℝ ↦ A (.inr j) u) hP
    change (∑ a, P a (.inr j) * P a u) = (1 : Matrix (Unit ⊕ J) (Unit ⊕ J) ℝ) (.inr j) u at h
    rw [Matrix.one_apply, if_neg (show Sum.inr j ≠ u by simp [u])] at h
    have hd' (a : Unit ⊕ J) : P a (.inr j) = if a = Sum.inr j then ((d j : ℤ) : ℝ) else 0 :=
      hd a j
    simp only [hd', ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr (Units.ne_zero (d j)))
  let C : Matrix Unit Unit ℝ := Matrix.diagonal fun _ ↦ P u u
  have hblock : P = Matrix.fromBlocks C 0 0 Q := by
    ext (a | a) (b | b)
    · cases a
      cases b
      simp [C, u]
    · have h := hd (.inl a) b
      change P (.inl a) (.inr b) = _ at h
      simpa [sharedCoordinates] using h
    · cases b
      exact hentry a
    · change P (.inr a) (.inr b) = Q a b
      exact (hd (.inr a) b).trans (by
        simpa [sharedCoordinates] using (hc a b).symm)
  have hdP : P.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp g.val.1.property).2
  have hdQ : Q.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp g.val.2.property).2
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, hdQ, mul_one] at hdP
  have hCu : P u u = 1 := by simpa [C] using hdP
  have hC : C = 1 := by simp [C, hCu, Matrix.diagonal_one]
  exact hblock.trans (by rw [hC])

/-- The quotient by the pointwise centralizer of the split directions
is the full signed permutation group for the odd orthogonal product.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
def typeB_splitWeylEquiv [Nonempty J] :
    N ⧸ (orthogonalProductSplitWeylAction e).ker ≃* SignedPermutation J :=
  QuotientGroup.quotientKerEquivOfSurjective _ typeB_splitWeylAction_surjective

open scoped BigOperators in
/-- The additional coordinate carries the total Weyl sign. On the shared
coordinates the two factors differ by the Weyl signs in source order.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem typeB_splitWeylAction_block (g : N) :
    let w := W g
    g.val.1.val = Matrix.fromBlocks
      (Matrix.diagonal fun _ : Unit ↦ ∏ j, (((w.left j : ℤ) : ℝ)))
      0 0 (g.val.2.val * Matrix.diagonal (fun j ↦ ((w.left (w.right j) : ℤ) : ℝ))) := by
  classical
  obtain ⟨σ, d, c, hd, hc⟩ := (orthogonalProduct_mem_splitNormalizer_iff e g.val).mp g.property
  have hw := orthogonalProductSplitWeylAction_eq_of_signedColumns e g σ d c hd hc
  let P := g.val.1.val
  let Q := g.val.2.val
  let u : Unit ⊕ J := Sum.inl ()
  let a (j : J) : ℝ := (((d j * c j : ℤˣ) : ℤ) : ℝ)
  let D := Matrix.diagonal a
  have hd' (x : Unit ⊕ J) (j : J) :
      P x (e j) = if x = e (σ j) then ((d j : ℤ) : ℝ) else 0 := hd x j
  have hc' (i j : J) : Q i j = if i = σ j then ((c j : ℤ) : ℝ) else 0 := hc i j
  have hcsq (j : J) : ((c j : ℤ) : ℝ) * ((c j : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (c j) with he | he <;> norm_num [he]
  have hasq (j : J) : a j * a j = 1 := by
    change (((d j * c j : ℤˣ) : ℤ) : ℝ) * (((d j * c j : ℤˣ) : ℤ) : ℝ) = 1
    rcases Int.units_eq_one_or (d j * c j) with he | he <;> rw [he] <;> norm_num
  have horth : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Unit ⊕ J) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.val.1.property).1
  have hzero (j : J) : P (Sum.inr j) u = 0 := by
    obtain ⟨i, rfl⟩ := σ.surjective j
    have he := congrArg (fun A : Matrix (Unit ⊕ J) (Unit ⊕ J) ℝ ↦ A (e i) u) horth
    change (∑ x, P x (e i) * P x u) = (1 : Matrix (Unit ⊕ J) (Unit ⊕ J) ℝ) (e i) u at he
    have hne : e i ≠ u := by simp [u, sharedCoordinates]
    rw [Matrix.one_apply, if_neg hne] at he
    simp only [hd', ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
    exact (mul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr (Units.ne_zero (d i)))
  let C : Matrix Unit Unit ℝ := Matrix.diagonal (fun _ ↦ P u u)
  have hblock : P = Matrix.fromBlocks C 0 0 (Q * D) := by
    ext (i | i) (j | j)
    · cases i
      cases j
      simp [C, u]
    · exact (hd (Sum.inl i) j).trans (by simp [sharedCoordinates])
    · cases j
      exact hzero i
    · change P (Sum.inr i) (e j) = (Q * D) i j
      rw [Matrix.mul_diagonal, hd', hc']
      by_cases hij : i = σ j
      · simp only [sharedCoordinates, Function.Embedding.coeFn_mk, hij,
          if_true, a, Units.val_mul, Int.cast_mul]
        symm
        calc
          _ = ((d j : ℤ) : ℝ) * (((c j : ℤ) : ℝ) * ((c j : ℤ) : ℝ)) := by ring
          _ = ((d j : ℤ) : ℝ) := by rw [hcsq, mul_one]
      · simp [sharedCoordinates, hij]
  have hdetC : C.det = P u u := by simp [C]
  have hdetQ : Q.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp g.val.2.property).2
  have hdetP : P.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp g.val.1.property).2
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, hdetC, Matrix.det_mul,
    hdetQ, one_mul, Matrix.det_diagonal] at hdetP
  have hprod : (∏ j, a j) * (∏ j, a j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp only [hasq, Finset.prod_const_one]
  have hCu : P u u = ∏ j, a j := by
    calc
      P u u = P u u * ((∏ j, a j) * (∏ j, a j)) := by rw [hprod, mul_one]
      _ = ∏ j, a j := by rw [← mul_assoc, hdetP, one_mul]
  dsimp only
  rw [hw]
  change P = Matrix.fromBlocks
    (Matrix.diagonal fun _ : Unit ↦ ∏ j, a (σ.symm j)) 0 0
    (Q * Matrix.diagonal (fun j ↦ a (σ.symm (σ j))))
  rw [hblock, Equiv.prod_comp σ.symm a]
  simp [C, D, hCu]

end Langlands.RealCoveringGroups
