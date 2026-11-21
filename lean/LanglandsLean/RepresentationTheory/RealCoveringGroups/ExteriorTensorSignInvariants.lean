import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Diagonal sign invariants in the tensor square of an exterior power

The home node is unitary_shimura.exterior_tensor_sign_invariants.

For ABPTV Lemma 12.1, the compact part of the standard split Cartan acts on
the exterior tensors by determinant-one diagonal sign matrices. The support
of an invariant tensor is diagonal, with additional complementary pairs
possible in middle degree.
-/

noncomputable section

open Module Set
open scoped BigOperators Matrix TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_positive_diagonal_separating {i j : ι} (hij : i ≠ j) :
    ∃ a : ι → ℝ, (∀ l, 0 < a l) ∧ (∏ l, a l) = 1 ∧ a i ≠ a j := by
  let f (b : ℝ) (j l : ι) := if l = j then b else 1
  let a (l : ι) := f 2 i l * f (1 / 2) j l
  refine ⟨a, ?_, ?_, ?_⟩
  · intro l
    apply mul_pos <;> dsimp [f] <;> split <;> norm_num
  · dsimp only [a]
    rw [Finset.prod_mul_distrib]
    simp only [f, Fintype.prod_ite_eq']
    norm_num
  · norm_num [a, f, hij, hij.symm]

/-- The centralizer of the positive determinant-one diagonal matrices in
the real special orthogonal group consists of the determinant-one sign matrices.

Blueprint: unitary_shimura.exterior_tensor_sign_invariants
-/
theorem specialOrthogonal_commute_positive_diagonal_iff (g : Matrix ι ι ℝ) :
    (g ∈ Matrix.specialOrthogonalGroup ι ℝ ∧
      ∀ a : ι → ℝ, (∀ i, 0 < a i) → (∏ i, a i) = 1 →
        Commute g (Matrix.diagonal a)) ↔
      ∃ d : ι → ℤˣ, (∏ i, d i) = 1 ∧
        g = Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℝ)) := by
  constructor
  · rintro ⟨hg, h⟩
    have hzero (i j : ι) (hij : i ≠ j) : g i j = 0 := by
      obtain ⟨a, hpos, hprod, hne⟩ := exists_positive_diagonal_separating hij
      have he := congrArg (fun B : Matrix ι ι ℝ ↦ B i j) (h a hpos hprod).eq
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
      by_contra hzero
      exact hne (mul_left_cancel₀ hzero (he.trans (mul_comm _ _))).symm
    have hd : g = Matrix.diagonal (fun i ↦ g i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [Matrix.diagonal_apply_ne _ hij, hzero i j hij]
    obtain ⟨horth, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hg
    have hsq (i : ι) : g i i * g i i = 1 := by
      have he := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp horth
      rw [hd] at he
      simpa [Matrix.diagonal_mul_diagonal] using congrArg (fun B : Matrix ι ι ℝ ↦ B i i) he
    let d (i : ι) : ℤˣ := if g i i = 1 then 1 else -1
    have hval (i : ι) : ((d i : ℤ) : ℝ) = g i i := by
      rcases mul_self_eq_one_iff.mp (hsq i) with h | h <;> norm_num [d, h]
    have hdet' : (∏ i, g i i) = 1 := by
      rwa [hd, Matrix.det_diagonal] at hdet
    have hcast : (((∏ i, d i : ℤˣ) : ℤ) : ℝ) = 1 := by
      simpa only [Units.coe_prod, Int.cast_prod, hval] using hdet'
    refine ⟨d, ?_, ?_⟩
    · apply Units.ext
      apply Int.cast_injective (α := ℝ)
      exact hcast.trans (by norm_num)
    · simpa only [hval] using hd
  · rintro ⟨d, hd, rfl⟩
    refine ⟨Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩, fun a _ _ ↦
      Matrix.commute_diagonal _ _⟩
    · apply (Matrix.mem_orthogonalGroup_iff ι ℝ).mpr
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      rcases Int.units_eq_one_or (d i) with hi | hi <;> norm_num [hi]
    · rw [Matrix.det_diagonal, ← Int.cast_prod, ← Units.coe_prod, hd]
      norm_num

/-- An orthogonal matrix normalizes the positive diagonal torus if and only
if it is a signed permutation matrix.

Blueprint: unitary_shimura.exterior_tensor_sign_invariants
-/
theorem orthogonal_normalizes_positive_diagonal_iff (g : Matrix ι ι ℝ)
    (hg : g ∈ Matrix.orthogonalGroup ι ℝ) :
    (∀ a : ι → ℝ, (∀ i, 0 < a i) → (∏ i, a i) = 1 →
      ∃ b : ι → ℝ, (∀ i, 0 < b i) ∧ (∏ i, b i) = 1 ∧
        Matrix.diagonal a * g = g * Matrix.diagonal b) ↔
    ∃ (σ : Equiv.Perm ι) (d : ι → ℤˣ), ∀ i j,
      g i j = if i = σ j then ((d j : ℤ) : ℝ) else 0 := by
  classical
  constructor
  · intro hn
    have horth := (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hg
    have hentry (j j' : ι) : ∑ i, g i j * g i j' = if j = j' then 1 else 0 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrArg (fun B : Matrix ι ι ℝ ↦ B j j') horth
    have hex (j : ι) : ∃ i, g i j ≠ 0 := by
      by_contra! h
      simpa [h] using hentry j j
    choose p hp using hex
    have hzero (i j : ι) (hi : i ≠ p j) : g i j = 0 := by
      obtain ⟨a, ha, hdet, hne⟩ := exists_positive_diagonal_separating hi
      obtain ⟨b, _, _, hcomm⟩ := hn a ha hdet
      have hcol (l : ι) (hl : g l j ≠ 0) : a l = b j := by
        have he := congrArg (fun B : Matrix ι ι ℝ ↦ B l j) hcomm
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
        exact mul_right_cancel₀ hl (he.trans (mul_comm _ _))
      by_contra hz
      exact hne ((hcol i hz).trans (hcol (p j) (hp j)).symm)
    have hsum (j j' : ι) :
        (∑ i, g i j * g i j') = g (p j) j * g (p j) j' := by
      apply Finset.sum_eq_single (p j)
      · intro i _ hi
        rw [hzero i j hi, zero_mul]
      · simp
    have hp_inj : Function.Injective p := by
      intro j j' he
      by_contra hj
      have h := hentry j j'
      rw [hsum, if_neg hj, he] at h
      exact (mul_ne_zero (he ▸ hp j) (hp j')) h
    let σ := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp_inj)
    let d (j : ι) : ℤˣ := if g (p j) j = 1 then 1 else -1
    refine ⟨σ, d, fun i j ↦ ?_⟩
    by_cases hi : i = p j
    · subst i
      have hs := hentry j j
      rw [hsum, if_pos rfl] at hs
      have he : ((d j : ℤ) : ℝ) = g (p j) j := by
        rcases mul_self_eq_one_iff.mp hs with h | h <;> norm_num [d, h]
      simpa only [σ, Equiv.ofBijective_apply, if_true] using he.symm
    · simpa only [σ, Equiv.ofBijective_apply, if_neg hi] using hzero i j hi
  · rintro ⟨σ, d, hd⟩ a ha hdet
    refine ⟨a ∘ σ, fun j ↦ ha (σ j), (Equiv.prod_comp σ a).trans hdet, ?_⟩
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hd]
    by_cases h : i = σ j
    · simp [h, mul_comm]
    · simp [h]

/-- Every permutation has a determinant-one signed permutation representative.

Blueprint: unitary_shimura.exterior_tensor_sign_invariants
-/
theorem exists_specialOrthogonal_signedPermutation [Nonempty ι] (σ : Equiv.Perm ι) :
    ∃ (g : Matrix ι ι ℝ) (d : ι → ℤˣ), g ∈ Matrix.specialOrthogonalGroup ι ℝ ∧
      ∀ i j, g i j = if i = σ j then ((d j : ℤ) : ℝ) else 0 := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  let ε : ℤˣ := Equiv.Perm.sign σ⁻¹
  let d (i : ι) : ℤˣ := if i = i₀ then ε else 1
  let u (i : ι) : ℝ := ((d i : ℤ) : ℝ)
  let P := σ⁻¹.permMatrix ℝ
  let D := Matrix.diagonal u
  have hD : D * Dᵀ = 1 := by
    dsimp only [D]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rcases Int.units_eq_one_or (d i) with h | h <;> norm_num [u, h]
  have hP : P * Pᵀ = 1 := by
    dsimp only [P]
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  refine ⟨P * D, d, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · apply (Matrix.mem_orthogonalGroup_iff ι ℝ).mpr
    calc
      (P * D) * (P * D)ᵀ = P * (D * Dᵀ) * Pᵀ := by rw [Matrix.transpose_mul, mul_assoc,
        mul_assoc, mul_assoc]
      _ = 1 := by rw [hD, mul_one, hP]
  · rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation]
    have h : (∏ i, u i) = ((ε : ℤ) : ℝ) := by
      simp_rw [u, d, apply_ite (fun z : ℤˣ ↦ ((z : ℤ) : ℝ))]
      simp only [Units.val_one, Int.cast_one, Fintype.prod_ite_eq']
    rw [h]
    change ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1
    rcases Int.units_eq_one_or ε with hε | hε <;> norm_num [hε]
  · intro i j
    rw [Matrix.mul_diagonal]
    have hPij : P i j = if i = σ j then 1 else 0 := by
      have htrans : P = (σ.permMatrix ℝ)ᵀ := (Matrix.transpose_permMatrix σ).symm
      rw [htrans, Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      simp [eq_comm]
    rw [hPij]
    split <;> simp [u]

private theorem prod_signs_mul_prod_signs (d : ι → ℤˣ) (S T : Finset ι) :
    (∏ i ∈ S, d i) * (∏ i ∈ T, d i) =
      ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ (i ∈ S ↔ i ∈ T)), d i := by
  rw [← Fintype.prod_ite_mem S d, ← Fintype.prod_ite_mem T d, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_ite_mem (Finset.univ.filter (fun i ↦ ¬ (i ∈ S ↔ i ∈ T))) d]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs, ht]

private theorem prod_even_signs_eq_one_iff (S : Finset ι) :
    (∀ d : ι → ℤˣ, (∏ i, d i) = 1 → (∏ i ∈ S, d i) = 1) ↔
      S = ∅ ∨ S = Finset.univ := by
  constructor
  · intro h
    by_contra! hS
    obtain ⟨a, ha⟩ := hS.1
    obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
      by_contra! h
      exact hS.2 (Finset.eq_univ_of_forall h)
    let ε (a i : ι) : ℤˣ := if i = a then -1 else 1
    have hprod (a : ι) (U : Finset ι) :
        (∏ i ∈ U, ε a i) = if a ∈ U then -1 else 1 := by
      simp [ε, Finset.prod_ite_eq']
    have hdet : (∏ i, ε a i * ε b i) = 1 := by
      rw [Finset.prod_mul_distrib, hprod, hprod]
      simp
    have hval := h (fun i ↦ ε a i * ε b i) hdet
    rw [Finset.prod_mul_distrib, hprod, hprod] at hval
    simp [ha, hb] at hval
  · rintro (rfl | rfl) d h
    · simp
    · exact h

/-- The product of the sign characters indexed by two subsets is trivial
on determinant-one signs precisely when the subsets are equal or complementary. -/
theorem prod_even_signs_mul_prod_eq_one_iff (S T : Finset ι) :
    (∀ d : ι → ℤˣ, (∏ i, d i) = 1 →
      (∏ i ∈ S, d i) * (∏ i ∈ T, d i) = 1) ↔ S = T ∨ T = Sᶜ := by
  simp_rw [prod_signs_mul_prod_signs]
  rw [prod_even_signs_eq_one_iff]
  apply or_congr
  · simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false, not_not]
  · simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_compl]
    exact forall_congr' fun _ ↦ by tauto

/-- Complementary indices in equal exterior degrees can occur only in middle degree.

Blueprint: unitary_shimura.exterior_tensor_sign_invariants
-/
theorem card_eq_two_mul_of_exteriorTensor_complement {k : ℕ}
    (S T : powersetCard ι k) (h : T.val = S.valᶜ) :
    Fintype.card ι = 2 * k := by
  have hc := Finset.card_compl_add_card S.val
  rw [← h, powersetCard.mem_iff.mp S.property, powersetCard.mem_iff.mp T.property] at hc
  omega

variable [LinearOrder ι]

local notation "W[" k "]" => (⋀[ℂ]^k (ι → ℂ))
local notation "e[" k "]" => Basis.exteriorPower k (Pi.basisFun ℂ ι)
local notation "b[" k "]" => Basis.tensorProduct e[k] e[k]

private def signCast (u : ℤˣ) : ℂ := ((u : ℤ) : ℂ)

private theorem signCast_eq_one_iff (u : ℤˣ) : signCast u = 1 ↔ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [signCast]

private theorem signCast_mul (u v : ℤˣ) : signCast (u * v) = signCast u * signCast v := by
  simp [signCast]

theorem exteriorPower_diagonal_basis (k : ℕ) (d : ι → ℂ)
    (S : powersetCard ι k) :
    exteriorPower.map k (Matrix.diagonal d).toLin' (e[k] S) =
      (∏ i ∈ S.val, d i) • e[k] S := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
  let f := powersetCard.ofFinEmbEquiv.symm S
  change exteriorPower.ιMulti ℂ k (fun j ↦
    (Matrix.diagonal d).toLin' (Pi.basisFun ℂ ι (f j))) =
      (∏ i ∈ S.val, d i) • exteriorPower.ιMulti ℂ k (fun j ↦ Pi.basisFun ℂ ι (f j))
  have hdiag (i : ι) :
      (Matrix.diagonal d).toLin' (Pi.basisFun ℂ ι i) = d i • Pi.basisFun ℂ ι i := by
    ext j
    simp [Matrix.diagonal_toLin', Pi.basisFun_apply, Pi.single_apply]
    split <;> simp_all
  simp_rw [hdiag]
  rw [AlternatingMap.map_smul_univ]
  have hS : Finset.univ.map f.toEmbedding = S.val := by
    have h := congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply S)
    simpa only [f, powersetCard.ofFinEmbEquiv_apply, powersetCard.val_ofFinEmb] using h
  rw [← hS, Finset.prod_map]
  rfl

private theorem exteriorTensor_diagonal_basis (r s : ℕ) (d : ι → ℤˣ)
    (p : powersetCard ι r × powersetCard ι s) :
    let A := (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))).toLin'
    TensorProduct.map (exteriorPower.map r A) (exteriorPower.map s A)
        (Basis.tensorProduct e[r] e[s] p) =
      signCast ((∏ i ∈ p.1.val, d i) * (∏ i ∈ p.2.val, d i)) •
        Basis.tensorProduct e[r] e[s] p := by
  let c : ℤˣ →* ℂ :=
    { toFun := signCast
      map_one' := by simp [signCast]
      map_mul' := signCast_mul }
  dsimp only
  simp only [Basis.tensorProduct_apply', TensorProduct.map_tmul, exteriorPower_diagonal_basis,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  have hχ : signCast ((∏ i ∈ p.1.val, d i) * (∏ i ∈ p.2.val, d i)) =
      (∏ i ∈ p.1.val, ((d i : ℤ) : ℂ)) * (∏ i ∈ p.2.val, ((d i : ℤ) : ℂ)) := by
    change c (_ * _) = _
    rw [map_mul, map_prod, map_prod]
    rfl
  rw [hχ]
  rw [mul_comm (∏ i ∈ p.2.val, ((d i : ℤ) : ℂ))]

theorem coord_diagonal_apply {κ V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Basis κ ℂ V) (A : V →ₗ[ℂ] V) (c : κ → ℂ)
    (h : ∀ p, A (B p) = c p • B p) (x : V) (p : κ) :
    B.repr (A x) p = c p * B.repr x p := by
  classical
  have hc : (B.coord p).comp A = c p • B.coord p := by
    apply B.ext
    intro q
    simp only [LinearMap.comp_apply, h, map_smul, LinearMap.smul_apply, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split <;> simp_all
  exact LinearMap.congr_fun hc x

/-- In any two exterior degrees, a tensor is fixed by all determinant-one
diagonal sign matrices if and only if its nonzero coordinates are indexed
by equal or complementary subsets.

Blueprint: unitary_shimura.exterior_tensor_sign_invariants
-/
theorem exteriorTensor_fixed_diagonal_signs_iff_of_degrees (r s : ℕ) (x : W[r] ⊗[ℂ] W[s]) :
    (∀ d : ι → ℤˣ, (∏ i, d i) = 1 →
      let A := (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))).toLin'
      TensorProduct.map (exteriorPower.map r A) (exteriorPower.map s A) x = x) ↔
    ∀ p : powersetCard ι r × powersetCard ι s, (Basis.tensorProduct e[r] e[s]).repr x p ≠ 0 →
      p.1.val = p.2.val ∨ p.2.val = p.1.valᶜ := by
  let b := Basis.tensorProduct e[r] e[s]
  have hcoord (d : ι → ℤˣ) (p : powersetCard ι r × powersetCard ι s) :=
    coord_diagonal_apply b _ _ (exteriorTensor_diagonal_basis r s d) x p
  constructor
  · intro h p hp
    apply (prod_even_signs_mul_prod_eq_one_iff p.1.val p.2.val).mp
    intro d hd
    have he := hcoord d p
    let A := (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))).toLin'
    have heq : TensorProduct.map (exteriorPower.map r A) (exteriorPower.map s A) x = x := h d hd
    change b.repr (TensorProduct.map (exteriorPower.map r A) (exteriorPower.map s A) x) p = _ at he
    rw [heq] at he
    exact (signCast_eq_one_iff _).mp (mul_right_cancel₀ hp (he.symm.trans (one_mul _).symm))
  · intro h d hd
    apply b.repr.injective
    ext p
    rw [hcoord]
    by_cases hp : b.repr x p = 0
    · rw [hp, mul_zero]
    · rw [(signCast_eq_one_iff _).mpr
        ((prod_even_signs_mul_prod_eq_one_iff _ _).mpr (h p hp) d hd), one_mul]

/-- The determinant-one sign criterion in equal exterior degrees. -/
theorem exteriorTensor_fixed_diagonal_signs_iff (k : ℕ) (x : W[k] ⊗[ℂ] W[k]) :
    (∀ d : ι → ℤˣ, (∏ i, d i) = 1 →
      let A := exteriorPower.map k (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))).toLin'
      TensorProduct.map A A x = x) ↔
    ∀ p : powersetCard ι k × powersetCard ι k, b[k].repr x p ≠ 0 →
      p.1.val = p.2.val ∨ p.2.val = p.1.valᶜ :=
  exteriorTensor_fixed_diagonal_signs_iff_of_degrees k k x


/-- Nonzero determinant-one sign invariants in two exterior degrees at
most half the dimension force equality of the two degrees.

Blueprint: unitary_shimura.exterior_tensor_sign_invariants
-/
theorem exteriorTensor_degrees_eq_of_nonzero_diagonal_sign_fixed (r s : ℕ)
    (hr : 2 * r ≤ Fintype.card ι) (hs : 2 * s ≤ Fintype.card ι)
    (x : W[r] ⊗[ℂ] W[s]) (hx : x ≠ 0)
    (h : ∀ d : ι → ℤˣ, (∏ i, d i) = 1 →
      let A := (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))).toLin'
      TensorProduct.map (exteriorPower.map r A) (exteriorPower.map s A) x = x) : r = s := by
  let b := Basis.tensorProduct e[r] e[s]
  obtain ⟨p, hp⟩ : ∃ p, b.repr x p ≠ 0 := by
    by_contra! hzero
    apply hx
    apply b.repr.injective
    ext p
    simpa using hzero p
  have hpr := powersetCard.mem_iff.mp p.1.property
  have hps := powersetCard.mem_iff.mp p.2.property
  rcases (exteriorTensor_fixed_diagonal_signs_iff_of_degrees r s x).mp h p hp with he | hc
  · rw [he] at hpr
    exact hpr.symm.trans hps
  · have hsum := Finset.card_compl_add_card p.1.val
    rw [← hc, hpr, hps] at hsum
    omega

/-- Independent coordinate signs fix precisely the tensors supported on
equal pairs of exterior basis indices.

Blueprint: unitary_shimura.type_c_exterior_tensor_diagonal
-/
theorem exteriorTensor_fixed_all_diagonal_signs_iff (k : ℕ) (x : W[k] ⊗[ℂ] W[k]) :
    (∀ d : ι → ℤˣ,
      let A := exteriorPower.map k (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))).toLin'
      TensorProduct.map A A x = x) ↔
    ∀ p : powersetCard ι k × powersetCard ι k, b[k].repr x p ≠ 0 → p.1 = p.2 := by
  classical
  have hcoord (d : ι → ℤˣ) (p : powersetCard ι k × powersetCard ι k) :=
    coord_diagonal_apply b[k] _ _ (exteriorTensor_diagonal_basis k k d) x p
  constructor
  · intro h p hp
    apply Subtype.ext
    ext i
    have hprod (S : Finset ι) :
        (∏ j ∈ S, Pi.mulSingle i (-1 : ℤˣ) j) = if i ∈ S then -1 else 1 := by
      by_cases hi : i ∈ S
      · rw [if_pos hi, Finset.prod_eq_single_of_mem i hi]
        · simp
        · intro j _ hji
          exact Pi.mulSingle_eq_of_ne hji _
      · rw [if_neg hi]
        apply Finset.prod_eq_one
        intro j hj
        have hji : j ≠ i := fun hji ↦ hi (hji ▸ hj)
        exact Pi.mulSingle_eq_of_ne hji _
    have he := hcoord (Pi.mulSingle i (-1 : ℤˣ)) p
    rw [h _, hprod, hprod] at he
    have hχ : signCast ((if i ∈ p.1.val then -1 else 1) *
        (if i ∈ p.2.val then -1 else 1)) = 1 :=
      mul_right_cancel₀ hp (he.symm.trans (one_mul _).symm)
    by_cases h₁ : i ∈ p.1.val <;> by_cases h₂ : i ∈ p.2.val
    · exact iff_of_true h₁ h₂
    · exfalso
      norm_num [h₁, h₂, signCast] at hχ
    · exfalso
      norm_num [h₁, h₂, signCast] at hχ
    · exact iff_of_false h₁ h₂
  · intro h d
    apply b[k].repr.injective
    ext p
    rw [hcoord]
    by_cases hp : b[k].repr x p = 0
    · rw [hp, mul_zero]
    · have hsq : (∏ i ∈ p.1.val, d i) * (∏ i ∈ p.1.val, d i) = 1 := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one
        intro i _
        rcases Int.units_eq_one_or (d i) with hi | hi <;> simp [hi]
      rw [← h p hp, hsq, (signCast_eq_one_iff 1).mpr rfl, one_mul]

/-- The fixed vectors of the compact centralizer of the standard positive split
torus have support on equal or complementary exterior basis indices.

Blueprint: unitary_shimura.exterior_tensor_sign_invariants
-/
theorem exteriorTensor_fixed_compact_centralizer_iff (k : ℕ) (x : W[k] ⊗[ℂ] W[k]) :
    (∀ g : Matrix ι ι ℝ, g ∈ Matrix.specialOrthogonalGroup ι ℝ →
      (∀ a : ι → ℝ, (∀ i, 0 < a i) → (∏ i, a i) = 1 →
        Commute g (Matrix.diagonal a)) →
      let A := exteriorPower.map k (g.map (algebraMap ℝ ℂ)).toLin'
      TensorProduct.map A A x = x) ↔
    ∀ p : powersetCard ι k × powersetCard ι k, b[k].repr x p ≠ 0 →
      p.1.val = p.2.val ∨ p.2.val = p.1.valᶜ := by
  rw [← exteriorTensor_fixed_diagonal_signs_iff]
  have hmap (d : ι → ℤˣ) :
      (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℝ))).map (algebraMap ℝ ℂ) =
        Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ)) := by
    rw [Matrix.diagonal_map (map_zero (algebraMap ℝ ℂ))]
    congr 1
  constructor
  · intro h d hd
    let g := Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℝ))
    obtain ⟨hg, hc⟩ := (specialOrthogonal_commute_positive_diagonal_iff g).mpr ⟨d, hd, rfl⟩
    simpa only [g, hmap] using h g hg hc
  · intro h g hg hc
    obtain ⟨d, hd, rfl⟩ := (specialOrthogonal_commute_positive_diagonal_iff g).mp ⟨hg, hc⟩
    simpa only [hmap] using h d hd

omit [DecidableEq ι] in
/-- The sign of reordering a coordinate exterior product depends only on
the permutation and the subset. -/
theorem exteriorPower_monomial_basis_uniformSign (k : ℕ) (σ : Equiv.Perm ι)
    (S : powersetCard ι k) :
    ∃ ε : ℤˣ, ∀ (R : Type) [CommRing R] (d : ι → R) (A : Module.End R (ι → R)),
      (∀ i, A (Pi.basisFun R ι i) = d i • Pi.basisFun R ι (σ i)) →
      exteriorPower.map k A (Basis.exteriorPower k (Pi.basisFun R ι) S) =
      ((∏ i ∈ S.val, d i) * ((ε : ℤ) : R)) •
        Basis.exteriorPower k (Pi.basisFun R ι) (powersetCard.map k σ.toEmbedding S) := by
  let T := powersetCard.map k σ.toEmbedding S
  let s := powersetCard.orderIsoOfFin S
  let t := powersetCard.orderIsoOfFin T
  let f : S.val ≃ T.val := S.val.equivMap σ.toEmbedding
  let τ : Equiv.Perm (Fin k) := (s.toEquiv.trans f).trans t.toEquiv.symm
  have hτ (j : Fin k) : (t (τ j) : ι) = σ (s j) := by
    change ((t.toEquiv (t.toEquiv.symm (f (s j)))) : ι) = _
    rw [Equiv.apply_symm_apply]
    rfl
  let ε := Equiv.Perm.sign τ
  refine ⟨ε, fun R _ d A hA ↦ ?_⟩
  let b := Basis.exteriorPower k (Pi.basisFun R ι)
  have hsign : ε • b T = ((ε : ℤ) : R) • b T := by
    change (ε : ℤ) • b T = ((ε : ℤ) : R) • b T
    exact (Int.cast_smul_eq_zsmul R (ε : ℤ) (b T)).symm
  have hprod : (∏ j : Fin k, d (s j)) = ∏ i ∈ S.val, d i := by
    let f := powersetCard.ofFinEmbEquiv.symm S
    have hS : Finset.univ.map f.toEmbedding = S.val := by
      have h := congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply S)
      simpa only [f, powersetCard.ofFinEmbEquiv_apply, powersetCard.val_ofFinEmb] using h
    calc
      (∏ j : Fin k, d (s j)) = ∏ i ∈ Finset.univ.map f.toEmbedding, d i := by
        rw [Finset.prod_map]
        rfl
      _ = ∏ i ∈ S.val, d i := congrArg (fun U : Finset ι ↦ ∏ i ∈ U, d i) hS
  calc
    exteriorPower.map k A (b S) =
        (∏ j : Fin k, d (s j)) • ε • b T := by
      dsimp only [b]
      simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
        exteriorPower.map_apply_ιMulti]
      change (exteriorPower.ιMulti R k) (fun j ↦ A (Pi.basisFun R ι (s j))) =
        _ • ε • (exteriorPower.ιMulti R k) (fun j ↦ Pi.basisFun R ι (t j))
      simp_rw [hA, ← hτ]
      rw [AlternatingMap.map_smul_univ]
      exact congrArg (fun x ↦ (∏ j : Fin k, d (s j)) • x)
        ((exteriorPower.ιMulti R k).map_perm (fun j ↦ Pi.basisFun R ι (t j)) τ)
    _ = _ := by rw [hprod, hsign, smul_smul]

omit [DecidableEq ι] in
/-- A complex monomial map acts on a coordinate exterior vector by the
product of its column scalars and the sign of the exterior reordering.
The sign is independent of the column scalars.

Blueprint: unitary_shimura.type_c_exterior_tensor_diagonal
-/
theorem exteriorPower_monomial_basis_commonSign (k : ℕ) (σ : Equiv.Perm ι)
    (S : powersetCard ι k) :
    ∃ ε : ℤˣ, ∀ (d : ι → ℂ) (A : Module.End ℂ (ι → ℂ)),
      (∀ i, A (Pi.basisFun ℂ ι i) = d i • Pi.basisFun ℂ ι (σ i)) →
      exteriorPower.map k A (e[k] S) =
      ((∏ i ∈ S.val, d i) * ((ε : ℤ) : ℂ)) • e[k] (powersetCard.map k σ.toEmbedding S) := by
  obtain ⟨ε, hε⟩ := exteriorPower_monomial_basis_uniformSign k σ S
  exact ⟨ε, hε ℂ⟩

omit [DecidableEq ι] in
/-- A complex monomial map acts on a coordinate exterior vector by the
product of its column scalars and the sign of the exterior reordering.

Blueprint: unitary_shimura.type_c_exterior_tensor_diagonal
-/
theorem exteriorPower_monomial_basis (k : ℕ) (σ : Equiv.Perm ι)
    (d : ι → ℂ) (A : Module.End ℂ (ι → ℂ))
    (hA : ∀ i, A (Pi.basisFun ℂ ι i) = d i • Pi.basisFun ℂ ι (σ i))
    (S : powersetCard ι k) :
    ∃ ε : ℤˣ, exteriorPower.map k A (e[k] S) =
      ((∏ i ∈ S.val, d i) * ((ε : ℤ) : ℂ)) •
        e[k] (powersetCard.map k σ.toEmbedding S) := by
  obtain ⟨ε, hε⟩ := exteriorPower_monomial_basis_commonSign k σ S
  exact ⟨ε, hε d A hA⟩

omit [DecidableEq ι] in
/-- A signed permutation sends each exterior basis vector to the
corresponding exterior basis vector times a scalar of square one.

Blueprint: unitary_shimura.exterior_tensor_sign_invariants
-/
theorem exteriorPower_signedPermutation_basis (k : ℕ) (σ : Equiv.Perm ι)
    (d : ι → ℤˣ) (A : Module.End ℂ (ι → ℂ))
    (hA : ∀ i, A (Pi.basisFun ℂ ι i) = ((d i : ℤ) : ℂ) • Pi.basisFun ℂ ι (σ i))
    (S : powersetCard ι k) :
    ∃ c : ℂ, c * c = 1 ∧
      exteriorPower.map k A (e[k] S) = c • e[k] (powersetCard.map k σ.toEmbedding S) := by
  obtain ⟨ε, hε⟩ := exteriorPower_monomial_basis k σ (fun i ↦ ((d i : ℤ) : ℂ)) A hA S
  let c : ℂ := ∏ i ∈ S.val, ((d i : ℤ) : ℂ)
  have hc : c * c = 1 := by
    dsimp only [c]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rcases Int.units_eq_one_or (d i) with h | h <;> norm_num [h]
  have hsq : signCast ε * signCast ε = 1 := by
    rcases Int.units_eq_one_or ε with h | h <;> norm_num [h, signCast]
  exact ⟨c * signCast ε, by rw [mul_mul_mul_comm, hc, hsq, one_mul], hε⟩

omit [DecidableEq ι] in
/-- On the diagonal exterior tensors a signed permutation acts by permuting
the subsets. The sign from ordering the exterior basis occurs twice.

Blueprint: unitary_shimura.exterior_tensor_sign_invariants
-/
theorem exteriorTensor_signedPermutation_diagonal (k : ℕ) (σ : Equiv.Perm ι)
    (d : ι → ℤˣ) (A : Module.End ℂ (ι → ℂ))
    (hA : ∀ i, A (Pi.basisFun ℂ ι i) = ((d i : ℤ) : ℂ) • Pi.basisFun ℂ ι (σ i))
    (S : powersetCard ι k) :
    TensorProduct.map (exteriorPower.map k A) (exteriorPower.map k A) (b[k] (S, S)) =
      b[k] (powersetCard.map k σ.toEmbedding S, powersetCard.map k σ.toEmbedding S) := by
  obtain ⟨c, hc, he⟩ := exteriorPower_signedPermutation_basis k σ d A hA S
  simp only [Basis.tensorProduct_apply', TensorProduct.map_tmul, he,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, hc, one_smul]

/-- The actual orthogonal normalizer acts on diagonal exterior tensors by
the permutation determined by the nonzero entries of its columns.

Blueprint: unitary_shimura.exterior_tensor_sign_invariants
-/
theorem exteriorTensor_normalizer_diagonal (g : Matrix ι ι ℝ)
    (hg : g ∈ Matrix.orthogonalGroup ι ℝ)
    (hn : ∀ a : ι → ℝ, (∀ i, 0 < a i) → (∏ i, a i) = 1 →
      ∃ b : ι → ℝ, (∀ i, 0 < b i) ∧ (∏ i, b i) = 1 ∧
        Matrix.diagonal a * g = g * Matrix.diagonal b) :
    ∃ σ : Equiv.Perm ι, ∀ (k : ℕ) (S : powersetCard ι k),
      let A := exteriorPower.map k (g.map (algebraMap ℝ ℂ)).toLin'
      TensorProduct.map A A (b[k] (S, S)) =
        b[k] (powersetCard.map k σ.toEmbedding S, powersetCard.map k σ.toEmbedding S) := by
  obtain ⟨σ, d, hd⟩ := (orthogonal_normalizes_positive_diagonal_iff g hg).mp hn
  refine ⟨σ, fun k S ↦ exteriorTensor_signedPermutation_diagonal k σ d _ ?_ S⟩
  intro i
  ext j
  rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.map_apply, hd, Pi.smul_apply, Pi.basisFun_apply, Pi.single_apply]
  by_cases h : j = σ i
  · simp [h]
  · simp [h]

end Langlands.RealCoveringGroups
