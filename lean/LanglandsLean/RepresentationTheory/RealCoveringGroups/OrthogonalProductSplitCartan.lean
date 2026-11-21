import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitNormalizer
import Mathlib.Analysis.Real.Sqrt

/-! # Split Cartan matrices of the orthogonal product

The home node is `unitary_shimura.orthogonal_product_split_diagonal`.
-/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

local notation "O[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type _)
local notation "K" => (O[T] × O[J])
local notation "S" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "D" => orthogonalProductSplitDiagonal

private def splitOffDiagonal (e : J ↪ T) (t : J → ℝ) : S :=
  Matrix.fromBlocks 0 (D e t) (D e t)ᵀ 0

/-- The block diagonal matrix associated to a pair of compact
orthogonal elements.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
def orthogonalProductBlockMatrix (g : K) : S :=
  Matrix.fromBlocks g.1.val 0 0 g.2.val

/-- The two diagonal blocks determine the compact product element.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProductBlockMatrix_injective :
    Function.Injective (orthogonalProductBlockMatrix (T := T) (J := J)) := by
  intro x y h
  apply Prod.ext <;> apply Subtype.ext
  · ext i j
    exact congrArg (fun A : S ↦ A (.inl i) (.inl j)) h
  · ext i j
    exact congrArg (fun A : S ↦ A (.inr i) (.inr j)) h

local notation "compactBlock" => orthogonalProductBlockMatrix

private theorem compactBlock_transpose_mul (g : K) :
    (compactBlock g)ᵀ * compactBlock g = 1 := by
  have hp := (Matrix.mem_orthogonalGroup_iff' T ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.1.property).1
  have hq := (Matrix.mem_orthogonalGroup_iff' J ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.2.property).1
  simp [orthogonalProductBlockMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_one, hp, hq]

private theorem compactBlock_mul_transpose (g : K) :
    compactBlock g * (compactBlock g)ᵀ = 1 := by
  have hp := (Matrix.mem_orthogonalGroup_iff T ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.1.property).1
  have hq := (Matrix.mem_orthogonalGroup_iff J ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.2.property).1
  simp [orthogonalProductBlockMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_one, hp, hq]

private theorem compactBlock_conj_split (e : J ↪ T) (g : K) (t u : J → ℝ)
    (h : g.1.val * D e t * g.2.valᵀ = D e u) :
    compactBlock g * splitOffDiagonal e t * (compactBlock g)ᵀ = splitOffDiagonal e u := by
  have h' := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at h'
  simp [orthogonalProductBlockMatrix, splitOffDiagonal, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply,
    h, h', Matrix.mul_assoc]

private theorem compactBlock_conj_toBlocks₁₂ (g : K) (x : S) :
    (compactBlock g * x * (compactBlock g)ᵀ).toBlocks₁₂ =
      g.1.val * x.toBlocks₁₂ * g.2.valᵀ := by
  conv_lhs => rw [← x.fromBlocks_toBlocks]
  simp [orthogonalProductBlockMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

omit [Fintype T] [DecidableEq J] in
private theorem splitDiagonal_mul_transpose (e : J ↪ T) (a b : J → ℝ) (r s : T) :
    (D e a * (D e b)ᵀ) r s = ∑ j, if r = e j ∧ s = e j then a j * b j else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, orthogonalProductSplitDiagonal,
    Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hr : r = e j <;> by_cases hs : s = e j <;> simp [hr, hs]

omit [Fintype J] in
private theorem splitDiagonal_transpose_mul (e : J ↪ T) (a b : J → ℝ) (i j : J) :
    ((D e a)ᵀ * D e b) i j = if i = j then a i * b i else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, orthogonalProductSplitDiagonal,
    Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, e.injective.eq_iff]

private theorem splitOffDiagonal_mul_eq_of_pointwise (e : J ↪ T)
    (a b c d : J → ℝ) (h : ∀ j, a j * b j = c j * d j) :
    splitOffDiagonal e a * splitOffDiagonal e b =
      splitOffDiagonal e c * splitOffDiagonal e d := by
  simp only [splitOffDiagonal, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero]
  congr 1
  · ext i j
    simp_rw [splitDiagonal_mul_transpose, h]
  · ext i j
    simp_rw [splitDiagonal_transpose_mul, h]

/-- On the coordinate plane spanned by the shared positive and negative
coordinate vectors, this matrix has diagonal entries `a j` and
off-diagonal entries `b j`. It is the identity on the unpaired
coordinate space.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
def orthogonalSplitCartanMatrix (e : J ↪ T) (a b : J → ℝ) : S :=
  1 + splitOffDiagonal e b + splitOffDiagonal e (a - 1) * splitOffDiagonal e 1

private theorem one_add_diagonal_sub_one {U : Type*} [DecidableEq U] (g : U → ℝ) :
    1 + Matrix.diagonal (g - 1) = Matrix.diagonal g := by
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

/-- In the positive and negative coordinates the two diagonal
blocks record the paired diagonal entries. The additional positive
coordinates have diagonal entry one.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalSplitCartanMatrix_blocks (e : J ↪ T) (a b : J → ℝ) :
    orthogonalSplitCartanMatrix e a b =
      Matrix.fromBlocks (Matrix.diagonal (Function.extend e a (fun _ ↦ 1)))
        (D e b) (D e b)ᵀ (Matrix.diagonal a) := by
  classical
  let aT := Function.extend e a (fun _ ↦ 1)
  have hu : D e (a - 1) * (D e 1)ᵀ = Matrix.diagonal (aT - 1) := by
    ext i j
    rw [splitDiagonal_mul_transpose, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp only [and_self, Pi.sub_apply, Pi.one_apply, mul_one]
      by_cases hp : ∃ k, e k = i
      · obtain ⟨k, rfl⟩ := hp
        simp [aT, e.injective.eq_iff, e.injective.extend_apply]
      · have hk (k : J) : i ≠ e k := fun h ↦ hp ⟨k, h.symm⟩
        simp [aT, hk, Function.extend_apply' _ _ _ hp]
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k _
      exact if_neg (fun h ↦ hij (h.1.trans h.2.symm))
  have hl : (D e (a - 1))ᵀ * D e 1 = Matrix.diagonal (a - 1) := by
    ext i j
    simp [splitDiagonal_transpose_mul, Matrix.diagonal_apply]
  change orthogonalSplitCartanMatrix e a b =
    Matrix.fromBlocks (Matrix.diagonal aT) (D e b) (D e b)ᵀ (Matrix.diagonal a)
  simp only [orthogonalSplitCartanMatrix, splitOffDiagonal, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hu, hl]
  rw [← Matrix.fromBlocks_one]
  ext (i | i) (j | j)
  · simpa only [Matrix.add_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, add_zero] using
      congrArg (fun X : Matrix T T ℝ ↦ X i j) (one_add_diagonal_sub_one aT)
  · simp
  · simp
  · simpa only [Matrix.add_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, add_zero] using
      congrArg (fun X : Matrix J J ℝ ↦ X i j) (one_add_diagonal_sub_one a)

/-- Every paired Cartan matrix commutes with every paired split direction.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem commute_orthogonalSplitCartanMatrix_splitDirection (e : J ↪ T) (a b x : J → ℝ) :
    Commute (orthogonalSplitCartanMatrix e a b)
      (Matrix.fromBlocks 0 (D e x) (D e x)ᵀ 0 : S) := by
  have hc (u v : J → ℝ) : Commute (splitOffDiagonal e u) (splitOffDiagonal e v) :=
    splitOffDiagonal_mul_eq_of_pointwise e u v v u (fun j ↦ mul_comm _ _)
  change Commute (1 + splitOffDiagonal e b + splitOffDiagonal e (a - 1) * splitOffDiagonal e 1)
    (splitOffDiagonal e x)
  exact ((Commute.one_left _).add_left (hc b x)).add_left ((hc (a - 1) x).mul_left (hc 1 x))

private theorem orthogonalSplitCartanMatrix_toBlocks₁₂ (e : J ↪ T) (a b : J → ℝ) :
    (orthogonalSplitCartanMatrix e a b).toBlocks₁₂ = D e b := by
  ext i j
  change (orthogonalSplitCartanMatrix e a b) (Sum.inl i) (Sum.inr j) = _
  simp [orthogonalSplitCartanMatrix, splitOffDiagonal, Matrix.fromBlocks_multiply]

set_option maxHeartbeats 1700000 in
/-- The paired hyperbolic matrices satisfy the one-parameter group law
in each split direction.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalSplitCartanMatrix_cosh_sinh_add (e : J ↪ T) (x : J → ℝ) (s t : ℝ) :
    orthogonalSplitCartanMatrix e (fun j ↦ Real.cosh ((s + t) * x j))
      (fun j ↦ Real.sinh ((s + t) * x j)) =
    orthogonalSplitCartanMatrix e (fun j ↦ Real.cosh (s * x j)) (fun j ↦ Real.sinh (s * x j)) *
      orthogonalSplitCartanMatrix e (fun j ↦ Real.cosh (t * x j)) (fun j ↦ Real.sinh (t * x j)) := by
  classical
  let a (u : ℝ) (j : J) := Real.cosh (u * x j)
  let b (u : ℝ) (j : J) := Real.sinh (u * x j)
  let A (u : ℝ) := Matrix.diagonal (Function.extend e (a u) (fun _ ↦ 1))
  let B (u : ℝ) := D e (b u)
  let C (u : ℝ) := Matrix.diagonal (a u)
  have hadd (u v : ℝ) (j : J) :
      a (u + v) j = a u j * a v j + b u j * b v j := by
    simp only [a, b, add_mul, Real.cosh_add]
  have hbadd (u v : ℝ) (j : J) :
      b (u + v) j = a u j * b v j + b u j * a v j := by
    simp only [a, b, add_mul, Real.sinh_add, add_comm]
  have hblock (u : ℝ) : orthogonalSplitCartanMatrix e (a u) (b u) =
      Matrix.fromBlocks (A u) (B u) (B u)ᵀ (C u) :=
    orthogonalSplitCartanMatrix_blocks e (a u) (b u)
  have h12 (u v : ℝ) : A u * B v + B u * C v = B (u + v) := by
    ext i j
    simp only [A, B, C, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      orthogonalProductSplitDiagonal, Matrix.of_apply]
    by_cases h : i = e j
    · subst i
      simp only [if_true, e.injective.extend_apply]
      exact (hbadd u v j).symm
    · simp [h]
  change orthogonalSplitCartanMatrix e (a (s + t)) (b (s + t)) =
    orthogonalSplitCartanMatrix e (a s) (b s) * orthogonalSplitCartanMatrix e (a t) (b t)
  rw [hblock, hblock, hblock, Matrix.fromBlocks_multiply]
  symm
  apply Matrix.fromBlocks_inj.mpr
  refine ⟨?_, h12 s t, ?_, ?_⟩
  · ext i j
    simp only [A, B, Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply,
      splitDiagonal_mul_transpose]
    by_cases hij : i = j
    · subst j
      simp only [if_true, and_self]
      by_cases hi : ∃ k, e k = i
      · obtain ⟨k, rfl⟩ := hi
        simp only [e.injective.extend_apply, e.injective.eq_iff, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, hadd]
      · have hne (k : J) : i ≠ e k := fun h ↦ hi ⟨k, h.symm⟩
        simp [Function.extend_apply' _ _ _ hi, hne]
    · have hne (k : J) : ¬ (i = e k ∧ j = e k) := fun h ↦ hij (h.1.trans h.2.symm)
      simp [hij, hne]
  · have h := congrArg Matrix.transpose (h12 t s)
    simpa only [Matrix.transpose_add, Matrix.transpose_mul, A, C, Matrix.diagonal_transpose,
      add_comm] using h
  · ext i j
    simp only [B, C, Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply,
      splitDiagonal_transpose_mul]
    by_cases hij : i = j
    · subst j
      simp only [if_true, hadd, add_comm]
    · simp [hij]

omit [Fintype J] [DecidableEq J] in
private theorem exists_cartanParameters (b : J → ℝ) :
    ∃ a : J → ℝ, ∀ j, a j ^ 2 - b j ^ 2 = 1 := by
  refine ⟨fun j ↦ Real.sqrt (1 + b j ^ 2), fun j ↦ ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- The Cartan matrices in the paired coordinate description.
The condition `a j ^ 2 - b j ^ 2 = 1` is the determinant-one
condition on each paired plane.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
def orthogonalSplitCartanMatrices (e : J ↪ T) : Set S :=
  {x | ∃ (a b : J → ℝ), (∀ j, a j ^ 2 - b j ^ 2 = 1) ∧
    x = orthogonalSplitCartanMatrix e a b}

/-- The compact intersection with the paired Cartan matrices
consists of simultaneous signs on the paired coordinates and
the identity on all remaining coordinates.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProductBlockMatrix_mem_splitCartanMatrices_iff (e : J ↪ T) (g : K) :
    compactBlock g ∈ orthogonalSplitCartanMatrices e ↔
    ∃ a : J → ℝ, (∀ j, a j ^ 2 = 1) ∧
      g.1.val = Matrix.diagonal (Function.extend e a (fun _ ↦ 1)) ∧
      g.2.val = Matrix.diagonal a := by
  constructor
  · rintro ⟨a, b, hab, hmat⟩
    rw [orthogonalSplitCartanMatrix_blocks, orthogonalProductBlockMatrix] at hmat
    obtain ⟨hP, hB, _, hQ⟩ := Matrix.fromBlocks_inj.mp hmat
    have hb (j : J) : b j = 0 := by
      have h := congrArg (fun X : Matrix T J ℝ ↦ X (e j) j) hB.symm
      simpa [orthogonalProductSplitDiagonal] using h
    exact ⟨a, fun j ↦ by simpa [hb j] using hab j, hP, hQ⟩
  · rintro ⟨a, ha, hP, hQ⟩
    refine ⟨a, 0, fun j ↦ by simpa using ha j, ?_⟩
    have hB : D e (0 : J → ℝ) = 0 := by
      ext i j
      simp [orthogonalProductSplitDiagonal]
    simp [orthogonalSplitCartanMatrix_blocks, orthogonalProductBlockMatrix, hP, hQ, hB]

private theorem compactBlock_conj_mul (g : K) (x y : S) :
    compactBlock g * (x * y) * (compactBlock g)ᵀ =
      (compactBlock g * x * (compactBlock g)ᵀ) *
      (compactBlock g * y * (compactBlock g)ᵀ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (compactBlock g)ᵀ (compactBlock g), compactBlock_transpose_mul, one_mul]

private theorem compactBlock_conj_cartan (e : J ↪ T) (g : K)
    (σ : Equiv.Perm J) (d c : J → ℤˣ)
    (hp : ∀ a j, g.1.val a (e j) = if a = e (σ j) then ((d j : ℤ) : ℝ) else 0)
    (hq : ∀ b j, g.2.val b j = if b = σ j then ((c j : ℤ) : ℝ) else 0)
    (a b : J → ℝ) :
    let m (j : J) := ((d (σ.symm j) : ℤ) : ℝ) * ((c (σ.symm j) : ℤ) : ℝ)
    compactBlock g * orthogonalSplitCartanMatrix e a b * (compactBlock g)ᵀ =
      orthogonalSplitCartanMatrix e (a ∘ σ.symm) (fun j ↦ m j * b (σ.symm j)) := by
  intro m
  have hconj (t : J → ℝ) :
      compactBlock g * splitOffDiagonal e t * (compactBlock g)ᵀ =
        splitOffDiagonal e (fun j ↦ m j * t (σ.symm j)) :=
    compactBlock_conj_split e g t _
      (orthogonalProduct_splitDiagonal_action_of_signedColumns e _ _ σ d c hp hq t)
  simp only [orthogonalSplitCartanMatrix, Matrix.mul_add, Matrix.add_mul, mul_one,
    compactBlock_mul_transpose, hconj, compactBlock_conj_mul, add_right_inj]
  apply splitOffDiagonal_mul_eq_of_pointwise
  intro j
  have hm : m j ^ 2 = 1 := by
    rcases Int.units_eq_one_or (d (σ.symm j)) with hd | hd <;>
      rcases Int.units_eq_one_or (c (σ.symm j)) with hc | hc <;> norm_num [m, hd, hc]
  simp only [Pi.sub_apply, Pi.one_apply, Function.comp_apply, mul_one]
  calc
    m j * (a (σ.symm j) - 1) * m j = m j ^ 2 * (a (σ.symm j) - 1) := by ring
    _ = a (σ.symm j) - 1 := by simp [hm]

/-- A compact block pair preserves the real Cartan matrices by
conjugation if and only if it stabilizes the split diagonal
directions.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProduct_preserves_splitCartanMatrices_iff (e : J ↪ T) (g : K) :
    Set.MapsTo (fun x ↦ compactBlock g * x * (compactBlock g)ᵀ)
      (orthogonalSplitCartanMatrices e) (orthogonalSplitCartanMatrices e) ↔
    g ∈ orthogonalProductSplitNormalizer e := by
  constructor
  · intro h
    apply (orthogonalProduct_mem_splitNormalizer_iff e g).mpr
    have hp := (Matrix.mem_orthogonalGroup_iff' T ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp g.1.property).1
    have hq := (Matrix.mem_orthogonalGroup_iff' J ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp g.2.property).1
    apply (orthogonalProduct_preserves_splitDiagonal_iff e _ _ hp hq).mp
    intro t r s hrs
    obtain ⟨a, ha⟩ := exists_cartanParameters t
    obtain ⟨c, b, _, hb⟩ := h (show orthogonalSplitCartanMatrix e a t ∈
      orthogonalSplitCartanMatrices e from ⟨a, t, ha, rfl⟩)
    have hz := congrArg Matrix.toBlocks₁₂ hb
    change (compactBlock g * orthogonalSplitCartanMatrix e a t *
      (compactBlock g)ᵀ).toBlocks₁₂ = (orthogonalSplitCartanMatrix e c b).toBlocks₁₂ at hz
    rw [compactBlock_conj_toBlocks₁₂, orthogonalSplitCartanMatrix_toBlocks₁₂,
      orthogonalSplitCartanMatrix_toBlocks₁₂] at hz
    rw [hz]
    exact if_neg hrs
  · intro hg x hx
    obtain ⟨σ, d, c, hp, hq⟩ := (orthogonalProduct_mem_splitNormalizer_iff e g).mp hg
    obtain ⟨a, b, hab, rfl⟩ := hx
    let m (j : J) := ((d (σ.symm j) : ℤ) : ℝ) * ((c (σ.symm j) : ℤ) : ℝ)
    refine ⟨a ∘ σ.symm, (fun j ↦ m j * b (σ.symm j)), ?_,
      compactBlock_conj_cartan e g σ d c hp hq a b⟩
    intro j
    have hm : m j ^ 2 = 1 := by
      rcases Int.units_eq_one_or (d (σ.symm j)) with hd | hd <;>
        rcases Int.units_eq_one_or (c (σ.symm j)) with hc | hc <;> norm_num [m, hd, hc]
    rw [mul_pow, hm, one_mul]
    exact hab (σ.symm j)

/-- The kernel of the signed Weyl action fixes the paired Cartan
matrices pointwise under compact conjugation.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProduct_fixes_splitCartanMatrices_iff (e : J ↪ T)
    (g : orthogonalProductSplitNormalizer e) :
    (∀ x ∈ orthogonalSplitCartanMatrices e, compactBlock g.val * x * (compactBlock g.val)ᵀ = x) ↔
      g ∈ (orthogonalProductSplitWeylAction e).ker := by
  rw [orthogonalProductSplitWeylAction_mem_ker_iff]
  constructor
  · intro h
    have hp := (Matrix.mem_orthogonalGroup_iff' T ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp g.val.1.property).1
    have hq := (Matrix.mem_orthogonalGroup_iff' J ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp g.val.2.property).1
    apply (orthogonalProduct_centralizes_splitDiagonal_iff e _ _ hp hq).mp
    intro b
    obtain ⟨a, ha⟩ := exists_cartanParameters b
    have hx := h _ ⟨a, b, ha, rfl⟩
    have hz := congrArg Matrix.toBlocks₁₂ hx
    simpa only [compactBlock_conj_toBlocks₁₂, orthogonalSplitCartanMatrix_toBlocks₁₂] using hz
  · rintro ⟨d, hp, hq⟩ x ⟨a, b, hab, rfl⟩
    have hx := compactBlock_conj_cartan e g.val 1 d d hp hq a b
    dsimp at hx
    rw [hx]
    congr 1
    funext j
    change ((d j : ℤ) : ℝ) * ((d j : ℤ) : ℝ) * b j = b j
    rcases Int.units_eq_one_or (d j) with hd | hd <;> norm_num [hd]

/-- Membership in the Cartan is determined by its matrix image when the
kernel of the matrix realization lies in the Cartan.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem mem_orthogonalSplitCartan_iff_matrix
    {G : Type*} [Group G] (e : J ↪ T) (A : Subgroup G) (f : G →* Sˣ)
    (hker : f.ker ≤ A)
    (hA : Set.range (fun a : A ↦ (f a.val : S)) = orthogonalSplitCartanMatrices e)
    (x : G) : x ∈ A ↔ (f x : S) ∈ orthogonalSplitCartanMatrices e := by
  rw [← hA]
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨a, ha⟩
    have he : f x = f a.val := Units.ext ha.symm
    have h : x * a.val⁻¹ ∈ A := hker (show f (x * a.val⁻¹) = 1 by
      rw [map_mul, map_inv, he, mul_inv_cancel])
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using A.mul_mem h a.property

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- An ambient normalizer element with compact block matrix is detected by
the split-direction stabilizer. It suffices that the Cartan be the inverse
image of the paired Cartan matrices and that its image meet each upper-right
paired diagonal direction.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer_of_preimage
    {G : Type*} [Group G] (e : J ↪ T) (A : Subgroup G) (f : G →* Sˣ)
    (hmem : ∀ x : G, x ∈ A ↔ (f x : S) ∈ orthogonalSplitCartanMatrices e)
    (hdir : ∀ t : J → ℝ, ∃ a : A, (f a.val : S).toBlocks₁₂ = D e t)
    (g : G) (k : K) (hg : (f g : S) = compactBlock k) :
    g ∈ Subgroup.normalizer (A : Set G) ↔ k ∈ orthogonalProductSplitNormalizer e := by
  have hinv (u : G) (v : K) (hu : (f u : S) = compactBlock v) :
      (f u⁻¹ : S) = (compactBlock v)ᵀ := by
    have h : compactBlock v * (f u⁻¹ : S) = 1 := by
      rw [← hu, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]
      rfl
    calc
      (f u⁻¹ : S) = (compactBlock v)ᵀ * (compactBlock v * (f u⁻¹ : S)) := by
        rw [← mul_assoc, compactBlock_transpose_mul, one_mul]
      _ = (compactBlock v)ᵀ := by rw [h, mul_one]
  have hconj (u x : G) (v : K) (hu : (f u : S) = compactBlock v) :
      (f (u * x * u⁻¹) : S) = compactBlock v * (f x : S) * (compactBlock v)ᵀ := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hu, hinv u v hu]
  have hginv : (f g⁻¹ : S) = compactBlock k⁻¹ := by
    have hm (v w : K) : compactBlock (v * w) = compactBlock v * compactBlock w := by
      simp [orthogonalProductBlockMatrix, Matrix.fromBlocks_multiply]
    have h : compactBlock k * compactBlock k⁻¹ = 1 := by
      rw [← hm, mul_inv_cancel]
      simp [orthogonalProductBlockMatrix, Matrix.fromBlocks_one]
    rw [hinv g k hg]
    calc
      (compactBlock k)ᵀ = (compactBlock k)ᵀ * (compactBlock k * compactBlock k⁻¹) := by
        rw [h, mul_one]
      _ = compactBlock k⁻¹ := by rw [← mul_assoc, compactBlock_transpose_mul, one_mul]
  have forward (u : G) (v : K) (hu : (f u : S) = compactBlock v)
      (hv : v ∈ orthogonalProductSplitNormalizer e) (x : G) (hx : x ∈ A) :
      u * x * u⁻¹ ∈ A := by
    apply (hmem _).mpr
    rw [hconj u x v hu]
    exact (orthogonalProduct_preserves_splitCartanMatrices_iff e v).mpr hv ((hmem x).mp hx)
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h
    apply (orthogonalProduct_mem_splitNormalizer_iff e k).mpr
    have hp := (Matrix.mem_orthogonalGroup_iff' T ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp k.1.property).1
    have hq := (Matrix.mem_orthogonalGroup_iff' J ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp k.2.property).1
    apply (orthogonalProduct_preserves_splitDiagonal_iff e _ _ hp hq).mp
    intro t r s hrs
    obtain ⟨a, ha⟩ := hdir t
    obtain ⟨u, v, _, huv⟩ := (hmem _).mp ((h a.val).mp a.property)
    rw [hconj g a.val k hg] at huv
    have hb := congrArg Matrix.toBlocks₁₂ huv
    rw [compactBlock_conj_toBlocks₁₂, ha, orthogonalSplitCartanMatrix_toBlocks₁₂] at hb
    rw [hb]
    exact if_neg hrs
  · intro hk x
    refine ⟨forward g k hg hk x, fun hx ↦ ?_⟩
    have h := forward g⁻¹ k⁻¹ hginv ((orthogonalProductSplitNormalizer e).inv_mem hk) _ hx
    simpa only [inv_inv, mul_assoc, mul_inv_cancel, inv_mul_cancel, inv_mul_cancel_left, mul_one] using h

set_option backward.isDefEq.respectTransparency false in
/-- An ambient normalizer element with compact block matrix is detected by
the split-direction stabilizer, when the Cartan has the indicated matrix image.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer
    {G : Type*} [Group G] (e : J ↪ T) (A : Subgroup G) (f : G →* Sˣ)
    (hker : f.ker ≤ A)
    (hA : Set.range (fun a : A ↦ (f a.val : S)) = orthogonalSplitCartanMatrices e)
    (g : G) (k : K) (hg : (f g : S) = compactBlock k) :
    g ∈ Subgroup.normalizer (A : Set G) ↔ k ∈ orthogonalProductSplitNormalizer e := by
  refine mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer_of_preimage e A f
    (mem_orthogonalSplitCartan_iff_matrix e A f hker hA) (fun t ↦ ?_) g k hg
  obtain ⟨u, hu⟩ := exists_cartanParameters t
  have hx : orthogonalSplitCartanMatrix e u t ∈ orthogonalSplitCartanMatrices e :=
    ⟨u, t, hu, rfl⟩
  rw [← hA] at hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ?_⟩
  change (f a.val : S) = orthogonalSplitCartanMatrix e u t at ha
  rw [ha, orthogonalSplitCartanMatrix_toBlocks₁₂]

end Langlands.RealCoveringGroups
