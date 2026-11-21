import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedCoordinateAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootVectors

/-! # The diagonal Cartan and its compact normalizer in type C

Home node: unitary_shimura.type_c_compact_normalizer.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Sp" => (Matrix.symplecticGroup ι ℝ : Type _)
local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ

/-- The diagonal subgroup of the real symplectic group.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
def symplecticDiagonalMatrixSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix.symplecticGroup ι ℝ) where
  carrier := {g | g.val.IsDiag}
  one_mem' := Matrix.isDiag_one
  mul_mem' := by
    intro a b ha hb
    change (a.val * b.val).IsDiag
    change a.val.IsDiag at ha
    change b.val.IsDiag at hb
    rw [← ha.diagonal_diag, ← hb.diagonal_diag, diagonal_mul_diagonal]
    exact isDiag_diagonal _
  inv_mem' := by
    intro a ha
    change a.val.IsDiag at ha
    change (a⁻¹).val.IsDiag
    rw [show (a⁻¹).val = a.val⁻¹ from SymplecticGroup.coe_inv' a,
      ← ha.diagonal_diag, Matrix.inv_diagonal]
    exact isDiag_diagonal _

local notation "A" => symplecticDiagonalMatrixSubgroup ι
local notation "KC" => symplecticOrthogonalSubgroup ι

private theorem exists_regular_symplecticDiagonalMatrix :
    ∃ a : Sp, a ∈ A ∧ Function.Injective a.val.diag := by
  let c (i : ι) : ℝ := ((Fintype.equivFin ι i).val : ℝ) + 2
  have hc (i : ι) : 1 < c i := by
    dsimp [c]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.equivFin ι i).val]
  have hc_inj : Function.Injective c := by
    intro i j h
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    exact_mod_cast (add_right_cancel h)
  let d := Matrix.diagonal c
  let e := Matrix.diagonal (fun i ↦ (c i)⁻¹)
  let a : Sp := ⟨fromBlocks d 0 0 e, by
    apply SymplecticGroup.fromBlocks_mem_iff.mpr
    simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero, true_and]
    rw [diagonal_transpose, diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans (hc i)))⟩
  refine ⟨a, (isDiag_diagonal _).fromBlocks (isDiag_diagonal _), ?_⟩
  have hsmall (i : ι) : (c i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hc i)
  rintro (i | i) (j | j) h
  · have he : c i = c j := by simpa [a, d, Matrix.diag] using h
    exact congrArg Sum.inl (hc_inj he)
  · have he : c i = (c j)⁻¹ := by simpa [a, d, e, Matrix.diag] using h
    linarith [hc i, hsmall j]
  · have he : (c i)⁻¹ = c j := by simpa [a, d, e, Matrix.diag] using h
    linarith [hc j, hsmall i]
  · have he : (c i)⁻¹ = (c j)⁻¹ := by simpa [a, e, Matrix.diag] using h
    exact congrArg Sum.inr (hc_inj (inv_injective he))

private theorem orthogonal_signedColumns_of_regular_diagonal {η : Type*}
    [Fintype η] [DecidableEq η] {X : Matrix η η ℝ}
    (hX : Xᵀ * X = 1) (a b : η → ℝ) (ha : Function.Injective a)
    (h : diagonal a * X = X * diagonal b) :
    ∃ (p : Equiv.Perm η) (d : η → ℤˣ), ∀ i j,
      X i j = if i = p j then ((d j : ℤ) : ℝ) else 0 := by
  classical
  have hentry (j j' : η) : ∑ i, X i j * X i j' = if j = j' then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun B : Matrix η η ℝ ↦ B j j') hX
  have hex (j : η) : ∃ i, X i j ≠ 0 := by
    by_contra! hz
    simpa [hz] using hentry j j
  choose p hp using hex
  have hcol (i j : η) (hi : X i j ≠ 0) : a i = b j := by
    have he := congrArg (fun B : Matrix η η ℝ ↦ B i j) h
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    exact mul_right_cancel₀ hi (he.trans (mul_comm _ _))
  have hzero (i j : η) (hi : i ≠ p j) : X i j = 0 := by
    by_contra hz
    exact hi (ha ((hcol i j hz).trans (hcol (p j) j (hp j)).symm))
  have hsum (j j' : η) : (∑ i, X i j * X i j') = X (p j) j * X (p j) j' := by
    apply Finset.sum_eq_single (p j)
    · intro i _ hi
      rw [hzero i j hi, zero_mul]
    · simp
  have hp_inj : Function.Injective p := by
    intro j j' he
    by_contra hj
    have hh := hentry j j'
    rw [hsum, if_neg hj, he] at hh
    exact (mul_ne_zero (he ▸ hp j) (hp j')) hh
  let σ := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp_inj)
  let d (j : η) : ℤˣ := if X (p j) j = 1 then 1 else -1
  refine ⟨σ, d, fun i j ↦ ?_⟩
  by_cases hi : i = p j
  · subst i
    have hs := hentry j j
    rw [hsum, if_pos rfl] at hs
    have he : ((d j : ℤ) : ℝ) = X (p j) j := by
      rcases mul_self_eq_one_iff.mp hs with h₁ | h₁ <;> norm_num [d, h₁]
    simpa only [σ, Equiv.ofBijective_apply, if_true] using he.symm
  · simpa only [σ, Equiv.ofBijective_apply, if_neg hi] using hzero i j hi

/-- A compact symplectic matrix normalizes the diagonal subgroup exactly
when it has a single nonzero entry, equal to a sign, in each row and column.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem mem_typeCCompactNormalizer_iff {g : Sp} (hg : g ∈ KC) :
    g ∈ Subgroup.normalizer (A : Set Sp) ↔
      ∃ (p : Equiv.Perm (ι ⊕ ι)) (d : ι ⊕ ι → ℤˣ), ∀ i j,
        g.val i j = if i = p j then ((d j : ℤ) : ℝ) else 0 := by
  rw [Subgroup.mem_normalizer_iff'']
  constructor
  · intro hn
    obtain ⟨a, ha, hainj⟩ := exists_regular_symplecticDiagonalMatrix (ι := ι)
    let b := g⁻¹ * a * g
    have hb := (hn a).mp ha
    change a.val.IsDiag at ha
    change b.val.IsDiag at hb
    have he : a * g = g * b := by
      dsimp [b]
      rw [← mul_assoc, mul_inv_cancel_left]
    have hm := congrArg Subtype.val he
    change a.val * g.val = g.val * b.val at hm
    rw [← ha.diagonal_diag, ← hb.diagonal_diag] at hm
    exact orthogonal_signedColumns_of_regular_diagonal
      ((Matrix.mem_orthogonalGroup_iff' (ι ⊕ ι) ℝ).mp hg) _ _ hainj hm
  · rintro ⟨p, d, hd⟩ a
    let b := g⁻¹ * a * g
    have he : a * g = g * b := by
      dsimp [b]
      rw [← mul_assoc, mul_inv_cancel_left]
    have hm := congrArg Subtype.val he
    change a.val * g.val = g.val * b.val at hm
    change a.val.IsDiag ↔ b.val.IsDiag
    constructor
    · intro ha i j hij
      have h := congrArg (fun X : R ↦ X (p i) j) hm
      rw [← ha.diagonal_diag, Matrix.diagonal_mul, hd, if_neg (p.injective.ne hij), mul_zero,
        Matrix.mul_apply, Finset.sum_eq_single i] at h
      · rw [hd, if_pos rfl] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (Int.cast_ne_zero.mpr (Units.ne_zero _))
      · intro l _ hl
        rw [hd, if_neg (fun h ↦ hl (p.injective h.symm)), zero_mul]
      · simp
    · intro hb i j hij
      let k := p.symm j
      have hkj : p k = j := p.apply_symm_apply j
      have h := congrArg (fun X : R ↦ X i k) hm
      rw [← hb.diagonal_diag, Matrix.mul_diagonal, hd, if_neg (hkj.symm ▸ hij), zero_mul,
        Matrix.mul_apply, Finset.sum_eq_single j] at h
      · rw [hd, if_pos hkj.symm] at h
        exact (mul_eq_zero.mp h).resolve_right (Int.cast_ne_zero.mpr (Units.ne_zero _))
      · intro l _ hl
        rw [hd, if_neg (fun he ↦ hl (he.trans hkj)), mul_zero]
      · simp


set_option quotPrecheck false in
local notation "N" => (show Subgroup Sp from KC ⊓ Subgroup.normalizer (A : Set Sp))
set_option quotPrecheck false in
local notation "inc" => Subgroup.inclusion (show N ≤ KC from inf_le_left)
set_option quotPrecheck false in
local notation "C" => (symplecticOrthogonalComplexMatrix (ι := ι)).comp inc

private def realSign (d : ℤˣ) : ℝ := ((d : ℤ) : ℝ)

private theorem realSign_ne_zero (d : ℤˣ) : realSign d ≠ 0 :=
  Int.cast_ne_zero.mpr (Units.ne_zero d)

private theorem normalizer_exists_complexColumns (g : N) :
    ∃ (σ : Equiv.Perm ι) (d : ι → ℂ),
      (∀ j, d j * d j = 1 ∨ d j * d j = -1) ∧
      ∀ i j, C g i j = if i = σ j then d j else 0 := by
  classical
  obtain ⟨p, ε, hp⟩ := (mem_typeCCompactNormalizer_iff g.property.1).mp g.property.2
  let π (j : ι) := Sum.elim id id (p (Sum.inl j))
  have hp_pair (j : ι) : p (Sum.inr j) = (p (Sum.inl j)).swap := by
    cases h : p (Sum.inl j) with
    | inl i =>
      have he := (symplecticOrthogonal_column_pair (inc g) i j).1
      change g.val.val (Sum.inr i) (Sum.inr j) = g.val.val (Sum.inl i) (Sum.inl j) at he
      rw [hp, hp, h, if_pos rfl] at he
      by_contra hn
      rw [Sum.swap_inl] at hn
      rw [if_neg (Ne.symm hn)] at he
      exact realSign_ne_zero _ he.symm
    | inr i =>
      have he := (symplecticOrthogonal_column_pair (inc g) i j).2
      change g.val.val (Sum.inl i) (Sum.inr j) = -g.val.val (Sum.inr i) (Sum.inl j) at he
      rw [hp, hp, h, if_pos rfl] at he
      by_contra hn
      rw [Sum.swap_inr] at hn
      rw [if_neg (Ne.symm hn), eq_comm, neg_eq_zero] at he
      exact realSign_ne_zero _ he
  have hπ : Function.Injective π := by
    intro i j he
    cases hi : p (Sum.inl i) with
    | inl a =>
      cases hj : p (Sum.inl j) with
      | inl b =>
        have hab : a = b := by simpa [π, hi, hj] using he
        exact Sum.inl_injective (p.injective (hi.trans ((congrArg Sum.inl hab).trans hj.symm)))
      | inr b =>
        have hab : a = b := by simpa [π, hi, hj] using he
        have hz := hp_pair j
        rw [hj, Sum.swap_inr, ← hab, ← hi] at hz
        exact (Sum.inr_ne_inl (p.injective hz)).elim
    | inr a =>
      cases hj : p (Sum.inl j) with
      | inl b =>
        have hab : a = b := by simpa [π, hi, hj] using he
        have hz := hp_pair i
        rw [hi, Sum.swap_inr, hab, ← hj] at hz
        exact (Sum.inr_ne_inl (p.injective hz)).elim
      | inr b =>
        have hab : a = b := by simpa [π, hi, hj] using he
        exact Sum.inl_injective (p.injective (hi.trans ((congrArg Sum.inr hab).trans hj.symm)))
  let σ := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ)
  let d (j : ι) : ℂ := Sum.elim (fun _ ↦ ((ε (Sum.inl j) : ℤ) : ℂ))
    (fun _ ↦ Complex.I * ((ε (Sum.inl j) : ℤ) : ℂ)) (p (Sum.inl j))
  refine ⟨σ, d, ?_, fun i j ↦ ?_⟩
  · intro j
    have he : ((ε (Sum.inl j) : ℤ) : ℂ) * ((ε (Sum.inl j) : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (ε (Sum.inl j)) with he | he <;> norm_num [he]
    cases h : p (Sum.inl j) with
    | inl a => exact Or.inl (by simpa [d, h] using he)
    | inr a =>
      apply Or.inr
      simp only [d, h, Sum.elim_inr]
      rw [mul_mul_mul_comm, Complex.I_mul_I, he, mul_one]
  · change symplecticOrthogonalComplexMatrix (inc g) i j = _
    rw [symplecticOrthogonalComplexMatrix_entry]
    change ((g.val.val (Sum.inl i) (Sum.inl j) : ℝ) : ℂ) +
      Complex.I * ((g.val.val (Sum.inr i) (Sum.inl j) : ℝ) : ℂ) = _
    rw [hp, hp]
    cases h : p (Sum.inl j) with
    | inl a =>
      by_cases hi : i = a <;> simp [σ, π, d, h, hi]
    | inr a =>
      by_cases hi : i = a <;> simp [σ, π, d, h, hi]


private def HasComplexColumns (X : Matrix ι ι ℂ) (g : SignedPermutation ι) : Prop :=
  ∃ d : ι → ℂ, (∀ j, d j * d j = ((g.left (g.right j) : ℤ) : ℂ)) ∧
    ∀ i j, X i j = if i = g.right j then d j else 0

private theorem complexSignCast_injective :
    Function.Injective (fun a : ℤˣ ↦ ((a : ℤ) : ℂ)) :=
  Int.cast_injective.comp Units.val_injective

omit [Fintype ι] in
private theorem hasComplexColumns_unique {X : Matrix ι ι ℂ} {g h : SignedPermutation ι}
    (hg : HasComplexColumns X g) (hh : HasComplexColumns X h) : g = h := by
  obtain ⟨d, hd, hX⟩ := hg
  obtain ⟨e, he, hY⟩ := hh
  have hp : g.right = h.right := by
    ext j
    by_contra hne
    have hz := (hX (g.right j) j).symm.trans (hY (g.right j) j)
    rw [if_pos rfl, if_neg hne] at hz
    have hv := hd j
    rw [hz, zero_mul] at hv
    exact (Int.cast_ne_zero.mpr (Units.ne_zero _) : ((g.left (g.right j) : ℤ) : ℂ) ≠ 0) hv.symm
  apply SemidirectProduct.ext
  · funext i
    let j := g.right.symm i
    have hj : g.right j = i := g.right.apply_symm_apply i
    have hj' : h.right j = i := hp ▸ hj
    apply complexSignCast_injective
    have hz := (hX i j).symm.trans (hY i j)
    rw [if_pos hj.symm, if_pos hj'.symm] at hz
    have hd' := hd j
    have he' := he j
    rw [hj] at hd'
    rw [hj'] at he'
    change ((g.left i : ℤ) : ℂ) = ((h.left i : ℤ) : ℂ)
    rw [← hd', ← he', hz]
  · exact hp

private theorem hasComplexColumns_mul {X Y : Matrix ι ι ℂ} {g h : SignedPermutation ι}
    (hX : HasComplexColumns X g) (hY : HasComplexColumns Y h) :
    HasComplexColumns (X * Y) (g * h) := by
  obtain ⟨d, hd, hX⟩ := hX
  obtain ⟨e, he, hY⟩ := hY
  refine ⟨fun j ↦ d (h.right j) * e j, ?_, ?_⟩
  · intro j
    rw [mul_mul_mul_comm, hd, he]
    change _ = ((↑(g.left (g.right (h.right j)) *
      h.left (g.right.symm (g.right (h.right j)))) : ℤ) : ℂ)
    rw [Equiv.symm_apply_apply, Units.val_mul, Int.cast_mul]
  · intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (h.right j)]
    · rw [hX, hY, if_pos rfl, SemidirectProduct.mul_right, Equiv.Perm.mul_apply]
      by_cases hj : i = g.right (h.right j) <;> simp [hj]
    · intro l _ hl
      rw [hY, if_neg hl, mul_zero]
    · simp

private theorem normalizer_exists_signedPermutation (g : N) :
    ∃ s : SignedPermutation ι, HasComplexColumns (C g) s := by
  obtain ⟨p, d, hd, hC⟩ := normalizer_exists_complexColumns g
  classical
  let ε (i : ι) : ℤˣ := if d (p.symm i) * d (p.symm i) = 1 then 1 else -1
  refine ⟨⟨ε, p⟩, d, ?_, hC⟩
  intro j
  change d j * d j = ((ε (p j) : ℤ) : ℂ)
  rcases hd j with h | h <;> norm_num [ε, h]

/-- The compact normalizer acts on the coordinate pairs by signed
permutations. The sign on each target coordinate is the squared complex
column scalar.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
def typeCCompactNormalizerSignedPermutation : ↥N →* SignedPermutation ι where
  toFun g := Classical.choose (normalizer_exists_signedPermutation g)
  map_one' := by
    apply hasComplexColumns_unique (Classical.choose_spec (normalizer_exists_signedPermutation 1))
    rw [map_one]
    refine ⟨fun _ ↦ 1, by simp, fun i j ↦ ?_⟩
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  map_mul' g h := by
    apply hasComplexColumns_unique
      (Classical.choose_spec (normalizer_exists_signedPermutation (g * h)))
    rw [map_mul]
    exact hasComplexColumns_mul (Classical.choose_spec (normalizer_exists_signedPermutation g))
      (Classical.choose_spec (normalizer_exists_signedPermutation h))

/-- The entries of a compact normalizer matrix have the complex phases
prescribed by the signed permutation homomorphism.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem typeCCompactNormalizerSignedPermutation_entries (g : N) :
    let s := typeCCompactNormalizerSignedPermutation g
    ∃ d : ι → ℂ, (∀ j, d j * d j = ((s.left (s.right j) : ℤ) : ℂ)) ∧
      ∀ i j, C g i j = if i = s.right j then d j else 0 :=
  Classical.choose_spec (normalizer_exists_signedPermutation g)


/-- The diagonal compact Cartan is the kernel of the signed permutation
of the coordinate pairs.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem typeCCompactNormalizerSignedPermutation_ker :
    (typeCCompactNormalizerSignedPermutation (ι := ι)).ker = (A).subgroupOf N := by
  ext g
  change typeCCompactNormalizerSignedPermutation g = 1 ↔ g.val.val.IsDiag
  constructor
  · intro h
    obtain ⟨d, hd, hC⟩ := typeCCompactNormalizerSignedPermutation_entries g
    have hsq (i : ι) : d i * d i = 1 := by simpa [h] using hd i
    have hr (i j : ι) (hij : i ≠ j) : g.val.val (Sum.inl i) (Sum.inl j) = 0 := by
      have he := hC i j
      change symplecticOrthogonalComplexMatrix (inc g) i j = _ at he
      rw [symplecticOrthogonalComplexMatrix_entry] at he
      have hre := congrArg Complex.re he
      simpa [h, hij, Complex.mul_re] using hre
    have hi (i j : ι) : g.val.val (Sum.inr i) (Sum.inl j) = 0 := by
      have he := hC i j
      change symplecticOrthogonalComplexMatrix (inc g) i j = _ at he
      rw [symplecticOrthogonalComplexMatrix_entry] at he
      have him := congrArg Complex.im he
      by_cases hij : i = j
      · subst i
        rcases mul_self_eq_one_iff.mp (hsq j) with hj | hj <;>
          simpa [h, hj, Complex.mul_im] using him
      · simpa [h, hij, Complex.mul_im] using him
    rintro (i | i) (j | j) hij
    · exact hr i j (fun hz ↦ hij (congrArg Sum.inl hz))
    · have he : g.val.val (Sum.inl i) (Sum.inr j) = -g.val.val (Sum.inr i) (Sum.inl j) :=
        (symplecticOrthogonal_column_pair (inc g) i j).2
      rw [he, hi, neg_zero]
    · exact hi i j
    · exact (symplecticOrthogonal_column_pair (inc g) i j).1.trans
        (hr i j (fun hz ↦ hij (congrArg Sum.inr hz)))
  · intro hg
    apply hasComplexColumns_unique (typeCCompactNormalizerSignedPermutation_entries g)
    have horth := (Matrix.mem_orthogonalGroup_iff' (ι ⊕ ι) ℝ).mp g.property.1
    have hsq (i : ι ⊕ ι) : g.val.val i i * g.val.val i i = 1 := by
      have he := congrArg (fun X : R ↦ X i i) horth
      rw [← hg.diagonal_diag, diagonal_transpose, diagonal_mul_diagonal,
        diagonal_apply_eq, Matrix.one_apply, if_pos rfl] at he
      exact he
    refine ⟨fun i ↦ (g.val.val (Sum.inl i) (Sum.inl i) : ℂ), ?_, ?_⟩
    · intro j
      simpa only [SemidirectProduct.one_left, SemidirectProduct.one_right, Pi.one_apply,
        Units.val_one, Int.cast_one, ← Complex.ofReal_mul, Complex.ofReal_one] using
        congrArg Complex.ofReal (hsq (Sum.inl j))
    · intro i j
      change symplecticOrthogonalComplexMatrix (inc g) i j = _
      rw [symplecticOrthogonalComplexMatrix_entry]
      change ((g.val.val (Sum.inl i) (Sum.inl j) : ℝ) : ℂ) +
        Complex.I * ((g.val.val (Sum.inr i) (Sum.inl j) : ℝ) : ℂ) = _
      rw [hg Sum.inr_ne_inl, Complex.ofReal_zero, mul_zero, add_zero]
      by_cases hij : i = j
      · subst i
        simp
      · rw [hg (fun he ↦ hij (Sum.inl_injective he))]
        simp [hij]


private theorem mem_typeCCompactNormalizer_of_complexColumns (g : KC)
    (p : Equiv.Perm ι) (d : ι → ℂ)
    (hd : ∀ j, d j = 1 ∨ d j = -1 ∨ d j = Complex.I ∨ d j = -Complex.I)
    (hC : ∀ i j, symplecticOrthogonalComplexMatrix g i j =
      if i = p j then d j else 0) :
    g.val ∈ Subgroup.normalizer (A : Set Sp) := by
  classical
  let flip (j : ι) : Bool := (d j).re == 0
  let π : ι ⊕ ι → ι ⊕ ι := Sum.elim
    (fun j ↦ if flip j then Sum.inr (p j) else Sum.inl (p j))
    (fun j ↦ if flip j then Sum.inl (p j) else Sum.inr (p j))
  let π' : ι ⊕ ι → ι ⊕ ι := Sum.elim
    (fun i ↦ if flip (p.symm i) then Sum.inr (p.symm i) else Sum.inl (p.symm i))
    (fun i ↦ if flip (p.symm i) then Sum.inl (p.symm i) else Sum.inr (p.symm i))
  have hπ : Function.LeftInverse π' π := by
    rintro (j | j) <;> by_cases hj : flip j <;> simp [π, π', hj]
  let σ : Equiv.Perm (ι ⊕ ι) := Equiv.ofBijective π
    (Finite.injective_iff_bijective.mp hπ.injective)
  let a (j : ι) : ℤˣ := if d j = 1 ∨ d j = Complex.I then 1 else -1
  let ε : ι ⊕ ι → ℤˣ := Sum.elim a (fun j ↦ if flip j then -a j else a j)
  apply (mem_typeCCompactNormalizer_iff g.property).mpr
  refine ⟨σ, ε, ?_⟩
  have hR (i j : ι) : g.val.val (Sum.inl i) (Sum.inl j) = if i = p j then (d j).re else 0 := by
    have h := hC i j
    rw [symplecticOrthogonalComplexMatrix_entry] at h
    have hr := congrArg Complex.re h
    by_cases hij : i = p j <;> simpa [hij, Complex.mul_re] using hr
  have hI (i j : ι) : g.val.val (Sum.inr i) (Sum.inl j) = if i = p j then (d j).im else 0 := by
    have h := hC i j
    rw [symplecticOrthogonalComplexMatrix_entry] at h
    have hi := congrArg Complex.im h
    by_cases hij : i = p j <;> simpa [hij, Complex.mul_im] using hi
  have hd' (j : ι) : (d j).re = (if flip j then 0 else ((a j : ℤ) : ℝ)) ∧
      (d j).im = (if flip j then ((a j : ℤ) : ℝ) else 0) := by
    have hI₁ : Complex.I ≠ 1 := fun h ↦ by simpa using congrArg Complex.im h
    have hnI₁ : -Complex.I ≠ 1 := fun h ↦ by
      have he := congrArg Complex.im h
      norm_num at he
    have hn₁I : (-1 : ℂ) ≠ Complex.I := fun h ↦ by
      have he := congrArg Complex.im h
      norm_num at he
    have hnI : -Complex.I ≠ Complex.I := fun h ↦ by
      have he := congrArg Complex.im h
      norm_num at he
    rcases hd j with h | h | h | h <;> norm_num [flip, a, h, hI₁, hnI₁, hn₁I, hnI]
  rintro (i | i) (j | j)
  · rw [hR, (hd' j).1]
    by_cases h : flip j <;> by_cases hij : i = p j <;> simp [σ, π, ε, h, hij]
  · rw [(symplecticOrthogonal_column_pair g i j).2, hI, (hd' j).2]
    by_cases h : flip j <;> by_cases hij : i = p j <;> simp [σ, π, ε, h, hij]
  · rw [hI, (hd' j).2]
    by_cases h : flip j <;> by_cases hij : i = p j <;> simp [σ, π, ε, h, hij]
  · rw [(symplecticOrthogonal_column_pair g i j).1, hR, (hd' j).1]
    by_cases h : flip j <;> by_cases hij : i = p j <;> simp [σ, π, ε, h, hij]

/-- Every signed permutation has a representative in the actual compact
normalizer of the diagonal symplectic Cartan.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem typeCCompactNormalizerSignedPermutation_surjective :
    Function.Surjective (typeCCompactNormalizerSignedPermutation (ι := ι)) := by
  classical
  intro s
  let t (i : ι) : ℝ := if s.left i = 1 then 0 else Real.pi / 2
  let r : KC := ⟨symplecticCoordinateRotations (Multiplicative.ofAdd t),
    symplecticCoordinateRotations_mem_orthogonal t⟩
  obtain ⟨p, hp⟩ := exists_symplecticOrthogonalComplexMatrix_permutation s.right
  let g := r * p
  let d (j : ι) : ℂ := if s.left (s.right j) = 1 then 1 else Complex.I
  have hr : symplecticOrthogonalComplexMatrix r =
      diagonal (fun i ↦ if s.left i = 1 then 1 else Complex.I) := by
    dsimp only [r]
    rw [symplecticOrthogonalComplexMatrix_coordinateRotations]
    congr 1
    funext i
    by_cases hi : s.left i = 1 <;> simp [t, hi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hC (i j : ι) : symplecticOrthogonalComplexMatrix g i j =
      if i = s.right j then d j else 0 := by
    rw [show g = r * p from rfl, map_mul, hr, hp, Matrix.diagonal_mul,
      ← Matrix.transpose_permMatrix, Matrix.transpose_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    by_cases hij : i = s.right j
    · subst i
      simp [d]
    · simp [d, hij, Ne.symm hij]
  have hg : g.val ∈ Subgroup.normalizer (A : Set Sp) :=
    mem_typeCCompactNormalizer_of_complexColumns g s.right d
      (fun j ↦ by by_cases h : s.left (s.right j) = 1 <;> simp [d, h]) hC
  let n : N := ⟨g.val, g.property, hg⟩
  refine ⟨n, hasComplexColumns_unique (typeCCompactNormalizerSignedPermutation_entries n) ?_⟩
  refine ⟨d, fun j ↦ ?_, hC⟩
  rcases Int.units_eq_one_or (s.left (s.right j)) with h | h <;>
    simp [d, h, Complex.I_mul_I]

/-- The actual compact Weyl quotient of the split symplectic matrix group
is the signed permutation group.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
def typeCCompactWeylEquiv : ↥N ⧸ (A).subgroupOf N ≃* SignedPermutation ι :=
  (QuotientGroup.quotientMulEquivOfEq typeCCompactNormalizerSignedPermutation_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ typeCCompactNormalizerSignedPermutation_surjective)


@[simp] theorem typeCCompactWeylEquiv_mk (g : N) :
    typeCCompactWeylEquiv (QuotientGroup.mk g) =
      typeCCompactNormalizerSignedPermutation g := rfl

/-- A coordinate quarter turn represents the sign change of that coordinate
in the compact Weyl quotient.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem typeC_coordinateQuarter_represents_sign (i : ι) (g : KC)
    (hg : symplecticOrthogonalComplexMatrix g = diagonal (fun j ↦ if j = i then Complex.I else 1)) :
    ∃ x : N, inc x = g ∧ typeCCompactWeylEquiv (QuotientGroup.mk x) =
      SemidirectProduct.inl (Pi.mulSingle i (-1 : ℤˣ)) := by
  let d (j : ι) : ℂ := if j = i then Complex.I else 1
  have hC (j k : ι) : symplecticOrthogonalComplexMatrix g j k =
      if j = (1 : Equiv.Perm ι) k then d k else 0 := by
    rw [hg]
    by_cases hjk : j = k <;> simp [hjk, d]
  have hN := mem_typeCCompactNormalizer_of_complexColumns g 1 d
    (fun j ↦ by by_cases hj : j = i <;> simp [d, hj]) hC
  let x : N := ⟨g.val, g.property, hN⟩
  refine ⟨x, Subtype.ext rfl, ?_⟩
  rw [typeCCompactWeylEquiv_mk]
  apply hasComplexColumns_unique (typeCCompactNormalizerSignedPermutation_entries x)
  refine ⟨d, ?_, hC⟩
  intro j
  change d j * d j = (((Pi.mulSingle i (-1 : ℤˣ) : ι → ℤˣ) j : ℤ) : ℂ)
  by_cases hj : j = i <;> simp [d, hj, Complex.I_mul_I, Pi.mulSingle_eq_of_ne]

/-- Conjugation by a compact normalizer element acts on the first
diagonal block of the split Cartan by its signed permutation.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem typeCCompactNormalizer_diagonal_intertwines (g : N) (x : ι → ℝ) :
    let s := typeCCompactNormalizerSignedPermutation g
    g.val.val * diagonal (symplecticDiagonalCoordinate x) =
      diagonal (symplecticDiagonalCoordinate (signedCoordinateRepresentation s x)) * g.val.val := by
  let s := typeCCompactNormalizerSignedPermutation g
  obtain ⟨d, hd, hC⟩ := typeCCompactNormalizerSignedPermutation_entries g
  have hRe (i j : ι) : g.val.val (Sum.inl i) (Sum.inl j) =
      if i = s.right j then (d j).re else 0 := by
    have h := hC i j
    change symplecticOrthogonalComplexMatrix (inc g) i j = _ at h
    rw [symplecticOrthogonalComplexMatrix_entry] at h
    have hr := congrArg Complex.re h
    by_cases hij : i = s.right j <;> simpa [s, hij, Complex.mul_re] using hr
  have hIm (i j : ι) : g.val.val (Sum.inr i) (Sum.inl j) =
      if i = s.right j then (d j).im else 0 := by
    have h := hC i j
    change symplecticOrthogonalComplexMatrix (inc g) i j = _ at h
    rw [symplecticOrthogonalComplexMatrix_entry] at h
    have hi := congrArg Complex.im h
    by_cases hij : i = s.right j <;> simpa [s, hij, Complex.mul_im] using hi
  let y := signedCoordinateRepresentation s x
  have hs (j : ι) : ((s.left (s.right j) : ℤ) : ℝ) = 1 ∧ (d j).im = 0 ∨
      ((s.left (s.right j) : ℤ) : ℝ) = -1 ∧ (d j).re = 0 := by
    have h := hd j
    change d j * d j = ((s.left (s.right j) : ℤ) : ℂ) at h
    rcases Int.units_eq_one_or (s.left (s.right j)) with hsign | hsign
    · rw [hsign] at h ⊢
      left
      have h' : d j * d j = (1 : ℂ) := by simpa using h
      rcases mul_self_eq_one_iff.mp h' with he | he <;> simp [he]
    · rw [hsign] at h ⊢
      right
      have h' : d j * d j = Complex.I * Complex.I := by simpa [Complex.I_mul_I] using h
      rcases mul_self_eq_mul_self_iff.mp h' with he | he <;> simp [he]
  have hRe' (i j : ι) :
      g.val.val (Sum.inl i) (Sum.inl j) * x j = y i * g.val.val (Sum.inl i) (Sum.inl j) := by
    rw [hRe]
    by_cases hij : i = s.right j
    · subst i
      simp only [y, signedCoordinateRepresentation_apply, s.right.symm_apply_apply]
      rcases hs j with ⟨h, _⟩ | ⟨_, h⟩
      · rw [h, one_mul, mul_comm]
      · simp [h]
    · simp [hij]
  have hIm' (i j : ι) :
      g.val.val (Sum.inr i) (Sum.inl j) * x j = -y i * g.val.val (Sum.inr i) (Sum.inl j) := by
    rw [hIm]
    by_cases hij : i = s.right j
    · subst i
      simp only [y, signedCoordinateRepresentation_apply, s.right.symm_apply_apply]
      rcases hs j with ⟨_, h⟩ | ⟨h, _⟩
      · simp [h]
      · rw [h, neg_one_mul, neg_neg, mul_comm]
    · simp [hij]
  change g.val.val * diagonal (symplecticDiagonalCoordinate x) =
    diagonal (symplecticDiagonalCoordinate y) * g.val.val
  ext (i | i) (j | j)
  all_goals simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, symplecticDiagonalCoordinate]
  · exact hRe' i j
  · have h : g.val.val (.inl i) (.inr j) = -g.val.val (.inr i) (.inl j) :=
      (symplecticOrthogonal_column_pair (inc g) i j).2
    rw [h]
    linarith only [hIm' i j]
  · exact hIm' i j
  · have h : g.val.val (.inr i) (.inr j) = g.val.val (.inl i) (.inl j) :=
      (symplecticOrthogonal_column_pair (inc g) i j).1
    rw [h]
    linarith only [hRe' i j]

/-- A compact symplectic matrix that carries a regular diagonal Lie
algebra element to a diagonal element belongs to the compact normalizer.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem mem_typeCCompactNormalizer_of_diagonal_intertwines
    (g : KC) (a b : ι ⊕ ι → ℝ) (ha : Function.Injective a)
    (h : diagonal a * g.val.val = g.val.val * diagonal b) :
    g.val ∈ Subgroup.normalizer (A : Set Sp) :=
  (mem_typeCCompactNormalizer_iff g.property).mpr
    (orthogonal_signedColumns_of_regular_diagonal
      ((Matrix.mem_orthogonalGroup_iff' (ι ⊕ ι) ℝ).mp g.property) a b ha h)

omit [DecidableEq ι] in
/-- The diagonal symplectic Lie algebra contains an element with distinct
diagonal entries.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem exists_injective_symplecticDiagonalCoordinate :
    ∃ x : ι → ℝ, Function.Injective (symplecticDiagonalCoordinate x) := by
  let x (i : ι) : ℝ := ((Fintype.equivFin ι i).val : ℝ) + 1
  have hx (i : ι) : 0 < x i := by
    dsimp [x]
    positivity
  have hi : Function.Injective x := by
    intro i j h
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    exact_mod_cast add_right_cancel h
  refine ⟨x, ?_⟩
  rintro (i | i) (j | j) h
  all_goals simp only [symplecticDiagonalCoordinate] at h
  · exact congrArg Sum.inl (hi h)
  · linarith [hx i, hx j]
  · linarith [hx i, hx j]
  · exact congrArg Sum.inr (hi (neg_injective h))

/-- The compact Cartan intersection is finite.

Blueprint: unitary_shimura.type_c_compact_normalizer
-/
theorem finite_typeCCompactCartanIntersection :
    Finite ↥((symplecticDiagonalMatrixSubgroup ι) ⊓ (symplecticOrthogonalSubgroup ι)) := by
  classical
  let T := (symplecticDiagonalMatrixSubgroup ι) ⊓ (symplecticOrthogonalSubgroup ι)
  let f (g : T) : (ι → ℤˣ) := fun i ↦ if g.val.val (Sum.inl i) (Sum.inl i) = 1 then 1 else -1
  have hs (g : T) (i : ι) : ((f g i : ℤ) : ℝ) = g.val.val (Sum.inl i) (Sum.inl i) := by
    have horth := (Matrix.mem_orthogonalGroup_iff' (ι ⊕ ι) ℝ).mp g.property.2
    have hd : g.val.val.IsDiag := g.property.1
    have h := congrArg (fun X : R ↦ X (Sum.inl i) (Sum.inl i)) horth
    rw [← hd.diagonal_diag, diagonal_transpose, diagonal_mul_diagonal,
      diagonal_apply_eq, Matrix.one_apply, if_pos rfl] at h
    rcases mul_self_eq_one_iff.mp h with he | he <;> norm_num [f, Matrix.diag] at he ⊢
    all_goals norm_num [he]
  apply Finite.of_injective f
  intro g h he
  have hg : g.val.val.IsDiag := g.property.1
  have hh : h.val.val.IsDiag := h.property.1
  have hdiag (i : ι) : g.val.val (Sum.inl i) (Sum.inl i) =
      h.val.val (Sum.inl i) (Sum.inl i) := by rw [← hs, ← hs, he]
  apply Subtype.ext
  apply Subtype.ext
  rw [← hg.diagonal_diag, ← hh.diagonal_diag]
  congr 1
  funext i
  cases i with
  | inl i => exact hdiag i
  | inr i =>
    exact ((symplecticOrthogonal_column_pair (⟨g.val, g.property.2⟩ : KC) i i).1.trans
      (hdiag i)).trans (symplecticOrthogonal_column_pair (⟨h.val, h.property.2⟩ : KC) i i).1.symm

end Langlands.RealCoveringGroups
