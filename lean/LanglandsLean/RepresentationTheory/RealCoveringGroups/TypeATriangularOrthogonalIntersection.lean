import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearOrthogonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInducingCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation

/-! # The compact intersection of the triangular and orthogonal subgroups in type A -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "H" => (GeneralLinearGroup.det.comp (K).subtype).ker
local notation "κ" => (H).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J))

set_option backward.isDefEq.respectTransparency false in
/-- The compact intersection consists of the diagonal sign matrices.

Blueprint: unitary_shimura.type_a_triangular_orthogonal_intersection
-/
theorem mem_typeATriangularOrthogonalInf_iff (g : G) :
    g ∈ B ⊓ K ↔ g.val.IsDiag ∧ ∀ i, g.val i i * g.val i i = 1 := by
  constructor
  · rintro ⟨hgB, hgK⟩
    have hk := (mem_typeAGeneralLinearOrthogonalSubgroup g).mp hgK
    let k := typeAOrthogonalToGeneralLinear J ⟨g.val, hk⟩
    have hInv : (g⁻¹ : G).val = g.valᵀ := by
      rw [← (show k = g from Units.ext rfl)]
      rfl
    have hUp : g.val.IsUpperTriangular := hgB
    have hLow : g.valᵀ.IsUpperTriangular := hInv ▸ (B).inv_mem hgB
    have hdiag : g.val.IsDiag := by
      intro p q hpq
      rcases lt_or_gt_of_ne hpq with h | h
      · exact hLow h
      · exact hUp h
    have hs := (Matrix.mem_orthogonalGroup_iff J ℝ).mp hk
    rw [← hdiag.diagonal_diag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_eq_one] at hs
    exact ⟨hdiag, fun i ↦ congrFun hs i⟩
  · rintro ⟨hdiag, hs⟩
    refine ⟨fun _ _ h ↦ hdiag h.ne', (mem_typeAGeneralLinearOrthogonalSubgroup g).mpr ?_⟩
    apply (Matrix.mem_orthogonalGroup_iff J ℝ).mpr
    rw [← hdiag.diagonal_diag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_eq_one]
    exact funext hs

/-- The original compact intersection is finite.

Blueprint: unitary_shimura.type_a_triangular_orthogonal_intersection
-/
theorem finite_typeATriangularOrthogonalInf : Finite ↥(B ⊓ K) := by
  let S : Set ℝ := {1, -1}
  have hs : Set.Finite S := (Set.finite_singleton (-1 : ℝ)).insert 1
  let := hs.to_subtype
  let d (g : ↥(B ⊓ K)) (i : J) : S :=
    ⟨g.val.val i i, by
      have h := (mem_typeATriangularOrthogonalInf_iff g.val).mp g.property
      simpa [S] using (mul_self_eq_one_iff.mp (h.2 i))⟩
  apply Finite.of_injective d
  intro g h he
  apply Subtype.ext
  apply Units.ext
  have hg := ((mem_typeATriangularOrthogonalInf_iff g.val).mp g.property).1
  have hh := ((mem_typeATriangularOrthogonalInf_iff h.val).mp h.property).1
  rw [← hg.diagonal_diag, ← hh.diagonal_diag]
  exact congrArg Matrix.diagonal (funext fun i ↦ congrArg Subtype.val (congrFun he i))

/-- Every element of the original compact intersection squares to the identity.

Blueprint: unitary_shimura.type_a_triangular_orthogonal_intersection
-/
theorem sq_typeATriangularOrthogonalInf (g : ↥(B ⊓ K)) : g ^ 2 = 1 := by
  obtain ⟨hdiag, hs⟩ := (mem_typeATriangularOrthogonalInf_iff g.val).mp g.property
  apply Subtype.ext
  apply Units.ext
  change (g.val.val : M) ^ 2 = 1
  rw [pow_two, ← hdiag.diagonal_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
  exact funext hs

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The half-turn of the original compact plane rotation is triangular.

Blueprint: unitary_shimura.type_a_triangular_orthogonal_intersection
-/
theorem typeAPlaneRotation_pi_mem_upperTriangular (e : Fin 2 ⊕ L ≃ J) :
    κ (typeACompactPlaneRotation e Real.pi) ∈ (B).comap (K).subtype := by
  intro i j hij
  change (typeACompactPlaneRotation e Real.pi).val i j = 0
  have hn : i ≠ j := hij.ne'
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  have hne : i ≠ j := fun h ↦ hn (congrArg e h)
  rw [typeACompactPlaneRotation_matrix, sl2Rotation_pi, Matrix.submatrix_apply,
    e.symm_apply_apply, e.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;>
    simp_all

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A sign matrix preserves the sense of rotation precisely when its two
signs on the coordinate plane agree.

Blueprint: unitary_shimura.type_a_triangular_orthogonal_intersection
-/
theorem typeAPlaneRotation_mul_diagonalSign (e : Fin 2 ⊕ L ≃ J)
    (d : ↥((B).comap (K).subtype)) (t : ℝ) :
    let r (s : ℝ) : K := κ (typeACompactPlaneRotation e s)
    let a := (d.val.val.val : M) (e (.inl 0)) (e (.inl 0))
    let b := (d.val.val.val : M) (e (.inl 1)) (e (.inl 1))
    r t * (d : K) = (d : K) * r (if a = b then t else -t) := by
  intro r a b
  have hm : d.val.val ∈ B ⊓ K := ⟨d.property, d.val.property⟩
  obtain ⟨hdiag, hs⟩ := (mem_typeATriangularOrthogonalInf_iff d.val.val).mp hm
  let s := (d.val.val.val : M).diag
  have hd : (d.val.val.val : M) = Matrix.diagonal s := hdiag.diagonal_diag.symm
  apply Subtype.ext
  apply Units.ext
  change (typeACompactPlaneRotation e t).val * d.val.val.val =
    d.val.val.val * (typeACompactPlaneRotation e (if a = b then t else -t)).val
  by_cases he : a = b
  · simp only [if_pos he]
    have h : s (e (.inl 0)) = s (e (.inl 1)) := he
    rw [hd, typeACompactPlaneRotation_matrix]
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply,
      e.symm_apply_apply, e.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> simp [h, mul_comm]
    · simp
    · simp
    · by_cases hij : i = j <;> simp [hij, mul_comm]
  · simp only [if_neg he]
    have h : s (e (.inl 0)) = -s (e (.inl 1)) := by
      change a = -b
      have ha : a = 1 ∨ a = -1 := mul_self_eq_one_iff.mp (hs (e (.inl 0)))
      have hb : b = 1 ∨ b = -1 := mul_self_eq_one_iff.mp (hs (e (.inl 1)))
      rcases ha with h₀ | h₀ <;> rcases hb with h₁ | h₁
      · exact (he (h₀.trans h₁.symm)).elim
      · norm_num [h₀, h₁]
      · norm_num [h₀, h₁]
      · exact (he (h₀.trans h₁.symm)).elim
    rw [hd, typeACompactPlaneRotation_matrix, typeACompactPlaneRotation_matrix]
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.submatrix_apply, e.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> simp [sl2Rotation, h] <;> ring
    · simp
    · simp
    · by_cases hij : i = j <;> simp [hij, mul_comm]

end Langlands.RealCoveringGroups
