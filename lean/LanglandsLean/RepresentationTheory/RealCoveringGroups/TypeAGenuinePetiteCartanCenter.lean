import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetitePlaneReversals
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedCoverCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutivePairing

/-! # The centre of the diagonal sign subgroup in the compact cover -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "S" => Matrix.specialOrthogonalGroup J ℝ
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
local notation "Mat" => Matrix J J ℝ

/-- The half rotation in a coordinate plane is a determinant-one
diagonal sign. -/
theorem typeA_planeRotation_half_mem_diagonalSigns {U : Type*} [Fintype U]
    [DecidableEq U] (e : Fin 2 ⊕ U ≃ J) :
    typeACompactPlaneRotation e Real.pi ∈ D := by
  have hdiag : (typeACompactPlaneRotation e Real.pi).val.IsDiag := by
    intro i j hij
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have he : i ≠ j := fun h ↦ hij (congrArg e h)
    rw [typeACompactPlaneRotation_matrix, Matrix.submatrix_apply, e.symm_apply_apply,
      e.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · have hne : i ≠ j := fun h ↦ he (congrArg Sum.inl h)
      fin_cases i <;> fin_cases j <;> simp_all [sl2Rotation, Real.sin_pi]
    · simp
    · simp
    · exact Matrix.one_apply_ne (fun h ↦ he (congrArg Sum.inr h))
  apply (mem_diagonalSignsToSpecialOrthogonal_range_iff _).mpr
  intro a _ _
  show (typeACompactPlaneRotation e Real.pi).val * Matrix.diagonal a =
    Matrix.diagonal a * (typeACompactPlaneRotation e Real.pi).val
  rw [← hdiag.diagonal_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  exact funext fun i ↦ mul_comm _ _

/-- Diagonal signs preserve or reverse an oriented coordinate rotation
according as the two signs on its plane agree or differ. -/
theorem typeA_planeRotation_mul_signs {U : Type*} [Fintype U]
    [DecidableEq U] (e : Fin 2 ⊕ U ≃ J)
    (d : determinantOneDiagonalSigns J) (t : ℝ) :
    let a := d.val (e (.inl 0))
    let b := d.val (e (.inl 1))
    let g := diagonalSignsToSpecialOrthogonal d
    g * typeACompactPlaneRotation e t =
      typeACompactPlaneRotation e (if a = b then t else -t) * g := by
  intro a b g
  let s (i : J) : ℝ := ((d.val i : ℤ) : ℝ)
  have hg : (g.val : Mat) = Matrix.diagonal s := rfl
  have hmatrix (v : ℝ) := typeACompactPlaneRotation_matrix e v
  apply Subtype.ext
  change (g.val : Mat) * (typeACompactPlaneRotation e t).val =
    (typeACompactPlaneRotation e (if a = b then t else -t)).val * (g.val : Mat)
  rw [hg, hmatrix, hmatrix]
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.submatrix_apply,
    e.symm_apply_apply, e.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · have hs (x : ℤˣ) : ((x : ℤ) : ℝ) = 1 ∨ ((x : ℤ) : ℝ) = -1 := by
      rcases Int.units_eq_one_or x with hx | hx <;> simp [hx]
    by_cases hab : a = b
    · have hsab : s (e (.inl 0)) = s (e (.inl 1)) := congrArg (fun x : ℤˣ ↦ ((x : ℤ) : ℝ)) hab
      fin_cases i <;> fin_cases j <;> simp [hab, hsab, mul_comm, sl2Rotation]
    · have hsab : s (e (.inl 0)) = -s (e (.inl 1)) := by
        change ((a : ℤ) : ℝ) = -((b : ℤ) : ℝ)
        have hne : ((a : ℤ) : ℝ) ≠ ((b : ℤ) : ℝ) := by
          intro h
          apply hab
          exact Units.ext (by exact_mod_cast h)
        rcases hs a with ha | ha <;> rcases hs b with hb | hb
        · exact (hne (ha.trans hb.symm)).elim
        · simp [ha, hb]
        · simp [ha, hb]
        · exact (hne (ha.trans hb.symm)).elim
      fin_cases i <;> fin_cases j <;> simp [hab, hsab, sl2Rotation] <;> ring
  · simp
  · simp
  · by_cases hij : i = j <;> simp [hij, mul_comm]

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [PreconnectedSpace K]

/-- In the connected compact double cover, an element central in the
inverse image of the diagonal sign subgroup lies above a scalar sign
matrix. Conversely every such lift is central. -/
theorem typeA_covered_diagonalSigns_center
    (C : RealCoveringGroup.AlgebraicDoubleCover S K)
    (hp : IsCoveringMap (C.proj : K → S))
    (γ : ∀ e : (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J, ℝ → K)
    (hγ : ∀ e, Continuous (γ e)) (h0 : ∀ e, γ e 0 = 1)
    (hadd : ∀ e s t, γ e (s + t) = γ e s * γ e t)
    (hz : ∀ e, γ e (2 * Real.pi) = C.z)
    (hproj : ∀ e t, C.proj (γ e t) = typeACompactPlaneRotation e t)
    (x : C.preimage D) :
    x ∈ Subgroup.center (C.preimage D) ↔
      ∀ i j, (C.proj x.val).val i i = (C.proj x.val).val j j := by
  obtain ⟨d, hd⟩ := x.property
  let s (i : J) : ℝ := ((d.val i : ℤ) : ℝ)
  have hx : (C.proj x.val).val = Matrix.diagonal s := by rw [← hd]; rfl
  constructor
  · intro h i j
    by_cases he : i = j
    · rw [he]
    obtain ⟨e, he₀, he₁⟩ := exists_typeA_planeIndexEquiv i j he
    let ε := decide (d.val (e (.inl 0)) = d.val (e (.inl 1)))
    have hp' (t : ℝ) : C.proj x.val * C.proj (γ e t) * (C.proj x.val)⁻¹ =
        C.proj (γ e (if ε then t else -t)) := by
      rw [hproj, hproj, ← hd, mul_inv_eq_iff_eq_mul]
      simpa only [ε, decide_eq_true_eq] using typeA_planeRotation_mul_signs e d t
    have hconj := conjugate_lifted_plane_rotation C hp (γ e) (hγ e) (h0 e) x.val ε hp'
    let a : C.preimage D :=
      ⟨γ e Real.pi, by change C.proj (γ e Real.pi) ∈ D; rw [hproj]; exact
        typeA_planeRotation_half_mem_diagonalSigns e⟩
    have hc : Commute x.val (γ e Real.pi) := by
      have he := (Subgroup.mem_center_iff.mp h) a
      exact (congrArg (fun a : C.preimage D ↦ a.val) he).symm
    have hε := preserves_plane_of_commutes_lifted_half_rotation C (γ e) (h0 e)
      (hadd e) (hz e) x.val ε hc hconj
    have hsigns : d.val i = d.val j := by
      simpa only [ε, decide_eq_true_eq, he₀, he₁] using hε
    simp only [hx, Matrix.diagonal_apply_eq, s, hsigns]
  · intro h
    have hc : C.proj x.val ∈ Subgroup.center S := by
      rw [Subgroup.mem_center_iff]
      intro g
      apply Subtype.ext
      change (g.val : Mat) * (C.proj x.val).val = (C.proj x.val).val * g.val
      rw [hx]
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (g.val i j)]
      congr 1
      simpa only [hx, Matrix.diagonal_apply_eq] using h j i
    have hc' : x.val ∈ Subgroup.center K := by
      rw [center_eq_preimage_center_of_preconnected C]
      exact hc
    exact Subgroup.mem_center_iff.mpr (fun g ↦ Subtype.ext ((Subgroup.mem_center_iff.mp hc') g.val))

/-- A determinant-one scalar sign in odd dimension is the identity. -/
theorem typeA_eq_one_of_constant_diagonalSigns_odd [Nonempty J]
    (hodd : Odd (Fintype.card J)) (d : determinantOneDiagonalSigns J)
    (hc : ∀ i j, d.val i = d.val j) : d = 1 := by
  classical
  let i : J := Classical.choice inferInstance
  have hprod : (d.val i) ^ Fintype.card J = 1 := by
    have he : d.val = fun _ ↦ d.val i := funext fun j ↦ hc j i
    have hd : ∏ j, d.val j = 1 := d.property
    rw [he, Finset.prod_const, Finset.card_univ] at hd
    exact hd
  rcases Int.units_eq_one_or (d.val i) with h | h
  · exact Subtype.ext (funext fun j ↦ (hc j i).trans h)
  · rw [h, hodd.neg_one_pow] at hprod
    have h' := congrArg (fun v : ℤˣ ↦ (v : ℤ)) hprod
    norm_num at h'

/-- In even dimension the negative scalar sign belongs to the
determinant-one diagonal sign subgroup. -/
theorem typeA_negOne_mem_detOne_diagonalSigns (heven : Even (Fintype.card J)) :
    (fun _ : J ↦ (-1 : ℤˣ)) ∈ determinantOneDiagonalSigns J := by
  change ∏ _ : J, (-1 : ℤˣ) = 1
  rw [Finset.prod_const, Finset.card_univ, heven.neg_one_pow]

/-- The fibres over a projected compact central element contain exactly
its two lifts, which differ by the covering involution. -/
theorem typeA_eq_or_eq_z_mul_of_proj_eq
    (C : RealCoveringGroup.AlgebraicDoubleCover S K) {a b : K}
    (h : C.proj a = C.proj b) : a = b ∨ a = C.z * b := by
  have hker : C.proj (a * b⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  rcases (C.kernel_iff _).mp hker with h₁ | h₂
  · exact Or.inl (mul_inv_eq_one.mp h₁)
  · exact Or.inr (mul_inv_eq_iff_eq_mul.mp h₂)

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- If each normalized endpoint acts on a joint eigenvector by its
sign, the ordered product of the endpoints acts by the product of
those signs multiplied by the corresponding power of $-\mathrm i$. -/
theorem typeA_half_rotation_product_apply_of_joint_sign
    {T : Type*} (μ : Representation ℂ K F) (a : T → K) (η : T → ℂ) (v : F)
    (hη : ∀ i, (Complex.I • μ (a i)) v = η i • v) (l : List T) :
    μ (l.map a).prod v = ((-Complex.I) ^ l.length * (l.map η).prod) • v := by
  have hv (i : T) : μ (a i) v = (-Complex.I * η i) • v := by
    have h := congrArg (fun x : F ↦ -Complex.I • x) (hη i)
    simpa only [LinearMap.smul_apply, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      using h
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, Module.End.mul_apply]
    rw [ih, map_smul, hv, smul_smul, pow_succ]
    congr 1
    ring

end Langlands.RealCoveringGroups
