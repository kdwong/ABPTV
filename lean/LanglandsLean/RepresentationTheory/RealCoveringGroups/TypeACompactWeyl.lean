import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSignInvariants
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotients

/-! # The compact Weyl quotient of the real special linear group

Home node: unitary_shimura.type_a_compact_weyl.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "G" => Matrix.SpecialLinearGroup ι ℝ
local notation "SO" => (Matrix.specialOrthogonalGroup ι ℝ : Type _)

private def specialLinearDiagonal (a : ι → ℝ) (ha : ∏ j, a j = 1) : G :=
  ⟨Matrix.diagonal a, Matrix.det_diagonal.trans ha⟩

/-- The full determinant-one diagonal Cartan of the real special linear group.

Blueprint: unitary_shimura.type_a_compact_weyl
-/
def specialLinearDiagonalCartan (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix.SpecialLinearGroup ι ℝ) where
  carrier := {g | ∃ a : ι → ℝ, g.val = Matrix.diagonal a}
  one_mem' := ⟨1, Matrix.diagonal_one.symm⟩
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    change g.val * h.val = Matrix.diagonal (a * b)
    rw [ha, hb, Matrix.diagonal_mul_diagonal]
    rfl
  inv_mem' := by
    rintro g ⟨a, ha⟩
    have hp : ∏ j, a j = 1 := by rw [← Matrix.det_diagonal, ← ha, g.property]
    have hn (j : ι) : a j ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp (hp.trans_ne one_ne_zero)) j (Finset.mem_univ j)
    let h := specialLinearDiagonal (fun j ↦ (a j)⁻¹)
      (by rw [Finset.prod_inv_distrib, hp, inv_one])
    have hgh : g * h = 1 := by
      apply Subtype.ext
      change g.val * Matrix.diagonal (fun j ↦ (a j)⁻¹) = 1
      rw [ha, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext j
      exact mul_inv_cancel₀ (hn j)
    exact ⟨fun j ↦ (a j)⁻¹, congrArg (fun x : Matrix.SpecialLinearGroup ι ℝ ↦ x.val) (inv_eq_of_mul_eq_one_right hgh)⟩

/-- The real special orthogonal group embeds into the real special linear group.

Blueprint: unitary_shimura.type_a_compact_weyl
-/
def specialOrthogonalToSpecialLinear (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Matrix.specialOrthogonalGroup ι ℝ : Type _) →* Matrix.SpecialLinearGroup ι ℝ where
  toFun g := ⟨g.val, (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The special orthogonal subgroup inside the real special linear group.

Blueprint: unitary_shimura.type_a_compact_weyl
-/
def specialLinearOrthogonalSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix.SpecialLinearGroup ι ℝ) :=
  (specialOrthogonalToSpecialLinear ι).range

/-- The inclusion of special orthogonal matrices identifies the abstract
matrix group with its subgroup of the real special linear group.

Blueprint: unitary_shimura.type_a_compact_weyl
-/
def specialOrthogonalEquivSpecialLinearOrthogonalSubgroup :
    SO ≃* specialLinearOrthogonalSubgroup ι :=
  MonoidHom.ofInjective (f := specialOrthogonalToSpecialLinear ι)
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : G ↦ x.val) h))

local notation "A" => specialLinearDiagonalCartan ι
local notation "K" => specialLinearOrthogonalSubgroup ι
set_option quotPrecheck false in
local notation "N" => (show Subgroup G from K ⊓ Subgroup.normalizer (A : Set G))

private theorem orthogonal_of_mem_specialLinearOrthogonalSubgroup {g : G} (hg : g ∈ K) :
    g.val ∈ Matrix.orthogonalGroup ι ℝ := by
  obtain ⟨u, rfl⟩ := hg
  exact (Matrix.mem_specialOrthogonalGroup_iff.mp u.property).1

private def HasSignedColumns (g : Matrix ι ι ℝ) (σ : Equiv.Perm ι) : Prop :=
  ∃ d : ι → ℤˣ, ∀ i j, g i j = if i = σ j then ((d j : ℤ) : ℝ) else 0

private theorem real_sign_ne_zero (d : ℤˣ) : ((d : ℤ) : ℝ) ≠ 0 :=
  Int.cast_ne_zero.mpr (Units.ne_zero d)

/-- A compact element normalizes the full diagonal Cartan precisely when
its matrix is a signed permutation matrix.

Blueprint: unitary_shimura.type_a_compact_weyl
-/
theorem mem_typeACompactNormalizer_iff {g : G} (hg : g ∈ K) :
    g ∈ Subgroup.normalizer (A : Set G) ↔
      ∃ (σ : Equiv.Perm ι) (d : ι → ℤˣ),
        ∀ i j, g.val i j = if i = σ j then ((d j : ℤ) : ℝ) else 0 := by
  rw [Subgroup.mem_normalizer_iff'']
  constructor
  · intro hn
    apply (orthogonal_normalizes_positive_diagonal_iff g.val
      (orthogonal_of_mem_specialLinearOrthogonalSubgroup hg)).mp
    intro a ha hp
    let s := specialLinearDiagonal a hp
    let t := g⁻¹ * s * g
    have hs : s ∈ A := show ∃ a' : ι → ℝ, s.val = Matrix.diagonal a' from ⟨a, rfl⟩
    have ht := (hn s).mp hs
    change ∃ b : ι → ℝ, t.val = Matrix.diagonal b at ht
    obtain ⟨b, hb⟩ := ht
    have hst : s * g = g * t := by
      dsimp [t]
      rw [← mul_assoc, mul_inv_cancel_left]
    have hmat : Matrix.diagonal a * g.val = g.val * Matrix.diagonal b := by
      have he := congrArg Subtype.val hst
      change Matrix.diagonal a * g.val = g.val * t.val at he
      simpa only [hb] using he
    refine ⟨b, fun j ↦ ?_, ?_, hmat⟩
    · have hcol : ∃ i, g.val i j ≠ 0 := by
        by_contra! hzero
        exact g.det_ne_zero (Matrix.det_eq_zero_of_column_eq_zero j hzero)
      obtain ⟨i, hi⟩ := hcol
      have he := congrArg (fun m : Matrix ι ι ℝ ↦ m i j) hmat
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (g.val i j)] at he
      exact (mul_right_cancel₀ hi he) ▸ ha i
    · rw [← Matrix.det_diagonal, ← hb]
      exact t.property
  · rintro ⟨σ, d, hd⟩ s
    have hconj (a : ι → ℝ) (hp : ∏ j, a j = 1) :
        g⁻¹ * specialLinearDiagonal a hp * g =
          specialLinearDiagonal (a ∘ σ) ((Equiv.prod_comp σ a).trans hp) := by
      apply mul_left_cancel (a := g)
      rw [← mul_assoc g, ← mul_assoc g, mul_inv_cancel, one_mul]
      apply Subtype.ext
      ext i j
      change (Matrix.diagonal a * g.val) i j = (g.val * Matrix.diagonal (a ∘ σ)) i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hd]
      by_cases h : i = σ j
      · simp [h, mul_comm]
      · simp [h]
    change (∃ a : ι → ℝ, s.val = Matrix.diagonal a) ↔
      (∃ b : ι → ℝ, (g⁻¹ * s * g).val = Matrix.diagonal b)
    constructor
    · rintro ⟨a, ha⟩
      have hp : ∏ j, a j = 1 := by rw [← Matrix.det_diagonal, ← ha, s.property]
      have hs : s = specialLinearDiagonal a hp := Subtype.ext ha
      rw [hs, hconj]
      exact ⟨_, rfl⟩
    · rintro ⟨b, hb⟩
      let a := b ∘ σ.symm
      have hp : ∏ j, a j = 1 := by
        change (∏ j, b (σ.symm j)) = 1
        rw [Equiv.prod_comp σ.symm b, ← Matrix.det_diagonal, ← hb]
        exact (g⁻¹ * s * g).property
      have he : g⁻¹ * s * g = g⁻¹ * specialLinearDiagonal a hp * g := by
        rw [hconj]
        apply Subtype.ext
        change _ = Matrix.diagonal (a ∘ σ)
        rw [hb]
        congr 1
        funext j
        simp [a]
      have hs := mul_left_cancel (mul_right_cancel he)
      exact ⟨a, congrArg Subtype.val hs⟩

omit [Fintype ι] in
private theorem signedColumns_unique {g : Matrix ι ι ℝ} {σ τ : Equiv.Perm ι}
    (hσ : HasSignedColumns g σ) (hτ : HasSignedColumns g τ) : σ = τ := by
  obtain ⟨d, hd⟩ := hσ
  obtain ⟨e, he⟩ := hτ
  ext j
  by_contra hn
  have h := (hd (σ j) j).symm.trans (he (σ j) j)
  rw [if_pos rfl, if_neg hn] at h
  exact real_sign_ne_zero (d j) h

private theorem signedColumns_mul {g h : Matrix ι ι ℝ} {σ τ : Equiv.Perm ι}
    (hg : HasSignedColumns g σ) (hh : HasSignedColumns h τ) :
    HasSignedColumns (g * h) (σ * τ) := by
  obtain ⟨d, hd⟩ := hg
  obtain ⟨e, he⟩ := hh
  refine ⟨fun j ↦ d (τ j) * e j, fun i j ↦ ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ j)]
  · rw [hd, he, if_pos rfl, Equiv.Perm.mul_apply, Units.val_mul, Int.cast_mul]
    by_cases hj : i = σ (τ j) <;> simp [hj]
  · intro l _ hl
    rw [he, if_neg hl, mul_zero]
  · simp

private theorem exists_signedColumns (g : N) : ∃ σ, HasSignedColumns g.val.val σ :=
  (mem_typeACompactNormalizer_iff g.property.1).mp g.property.2

/-- The permutation determined by the nonzero entries of the columns
of a compact normalizer matrix.

Blueprint: unitary_shimura.type_a_compact_weyl
-/
def typeACompactNormalizerPermutation :
    ↥N →* Equiv.Perm ι where
  toFun g := Classical.choose (exists_signedColumns g)
  map_one' := signedColumns_unique (Classical.choose_spec (exists_signedColumns 1))
    ⟨1, fun i j ↦ by
      simp only [Equiv.Perm.one_apply, Pi.one_apply, Units.val_one, Int.cast_one]
      change (1 : Matrix ι ι ℝ) i j = if i = j then 1 else 0
      rw [Matrix.one_apply]⟩
  map_mul' g h := signedColumns_unique (Classical.choose_spec (exists_signedColumns (g * h)))
    (signedColumns_mul (Classical.choose_spec (exists_signedColumns g))
      (Classical.choose_spec (exists_signedColumns h)))

/-- Each compact normalizer element is a signed permutation matrix for
the permutation assigned by the normalizer homomorphism.

Blueprint: unitary_shimura.type_a_compact_weyl
-/
theorem typeACompactNormalizerPermutation_entries (g : N) :
    ∃ d : ι → ℤˣ, ∀ i j,
      g.val.val i j = if i = typeACompactNormalizerPermutation g j then ((d j : ℤ) : ℝ) else 0 :=
  Classical.choose_spec (exists_signedColumns g)

/-- The kernel of the compact normalizer permutation consists of the
compact elements of the diagonal Cartan.

Blueprint: unitary_shimura.type_a_compact_weyl
-/
theorem typeACompactNormalizerPermutation_ker :
    (typeACompactNormalizerPermutation (ι := ι)).ker = (A).subgroupOf N := by
  ext g
  change typeACompactNormalizerPermutation g = 1 ↔ ∃ a, g.val.val = Matrix.diagonal a
  constructor
  · intro h
    obtain ⟨d, hd⟩ := typeACompactNormalizerPermutation_entries g
    refine ⟨fun j ↦ ((d j : ℤ) : ℝ), ?_⟩
    ext i j
    by_cases hij : i = j
    · subst i
      simpa [h, Matrix.diagonal_apply] using hd j j
    · simpa [h, Matrix.diagonal_apply, hij] using hd i j
  · rintro ⟨a, ha⟩
    obtain ⟨d, hd⟩ := typeACompactNormalizerPermutation_entries g
    ext j
    change typeACompactNormalizerPermutation g j = j
    by_contra hn
    have h := hd (typeACompactNormalizerPermutation g j) j
    rw [if_pos rfl, ha, Matrix.diagonal_apply_ne _ hn] at h
    exact real_sign_ne_zero (d j) h.symm

/-- Every permutation has a representative in the compact normalizer.

Blueprint: unitary_shimura.type_a_compact_weyl
-/
theorem typeACompactNormalizerPermutation_surjective [Nonempty ι] :
    Function.Surjective (typeACompactNormalizerPermutation (ι := ι)) := by
  intro σ
  obtain ⟨m, d, hm, hd⟩ := exists_specialOrthogonal_signedPermutation σ
  let g := specialOrthogonalToSpecialLinear ι ⟨m, hm⟩
  have hg : g ∈ K := ⟨⟨m, hm⟩, rfl⟩
  let n : N := ⟨g, hg, (mem_typeACompactNormalizer_iff hg).mpr ⟨σ, d, hd⟩⟩
  exact ⟨n, signedColumns_unique (typeACompactNormalizerPermutation_entries n) ⟨d, hd⟩⟩

/-- The compact Weyl quotient for the diagonal Cartan of the real special
linear group is the symmetric group of the coordinate set.

Blueprint: unitary_shimura.type_a_compact_weyl
-/
def typeACompactWeylEquiv [Nonempty ι] : N ⧸ (A).subgroupOf N ≃* Equiv.Perm ι :=
  (QuotientGroup.quotientMulEquivOfEq typeACompactNormalizerPermutation_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ typeACompactNormalizerPermutation_surjective)

@[simp] theorem typeACompactWeylEquiv_mk [Nonempty ι] (g : N) :
    typeACompactWeylEquiv (QuotientGroup.mk g) = typeACompactNormalizerPermutation g := rfl


/-- The compact normalizer acts through its special orthogonal matrices.

Blueprint: unitary_shimura.type_a_compact_weyl
-/
def typeACompactNormalizerToOrthogonal : ↥N →* SO :=
  (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := ι)).symm.toMonoidHom.comp
    (Subgroup.inclusion (show N ≤ K from inf_le_left))

@[simp] theorem typeACompactNormalizerToOrthogonal_matrix (g : N) :
    (typeACompactNormalizerToOrthogonal g).val = g.val.val := by
  let e := specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := ι)
  let k : K := Subgroup.inclusion (show N ≤ K from inf_le_left) g
  exact congrArg (fun x : K ↦ x.val.val) (e.apply_symm_apply k)

end Langlands.RealCoveringGroups
