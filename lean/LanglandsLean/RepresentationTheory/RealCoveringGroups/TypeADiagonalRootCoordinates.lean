import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalLieCartan
import Mathlib.Algebra.Lie.Weights.Killing

/-! # Roots of the diagonal Cartan in type A -/

noncomputable section

open Matrix LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J V : Type*} [Fintype J] [DecidableEq J] [LieRing V] [LieAlgebra ℝ V]

local notation "M" => Matrix J J ℝ
local notation "L" => SpecialLinear.sl J ℝ

/-- The diagonal Cartan under a specified trace-zero matrix realization.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
def typeADiagonalCartanIn (D : V ≃ₗ⁅ℝ⁆ L) : LieSubalgebra ℝ V :=
  typeADiagonalLieCartan.comap D.toLieHom

/-- The inverse image of the diagonal subalgebra is Cartan.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
theorem typeADiagonalCartanIn_isCartan (D : V ≃ₗ⁅ℝ⁆ L) :
    (typeADiagonalCartanIn D).IsCartanSubalgebra := by
  let a := typeADiagonalCartanIn D
  let H := typeADiagonalLieCartan (J := J)
  let : IsLieAbelian a := ⟨fun X Y ↦ Subtype.ext (D.injective (by
    have hx : (D X.val : M).IsDiag := X.property
    have hy : (D Y.val : M).IsDiag := Y.property
    change D ⁅X.val, Y.val⁆ = D 0
    rw [map_zero, D.map_lie]
    apply Subtype.ext
    change (D X.val : M) * (D Y.val : M) - (D Y.val : M) * (D X.val : M) = 0
    apply sub_eq_zero.mpr
    rw [← hx.diagonal_diag, ← hy.diagonal_diag]
    exact (Matrix.commute_diagonal _ _).eq))⟩
  refine ⟨inferInstance, le_antisymm ?_ a.le_normalizer⟩
  intro X hX
  have h : D X ∈ H.normalizer := by
    apply (H.mem_normalizer_iff _).mpr
    intro Y hY
    have hy : D.symm Y ∈ a := by
      change D (D.symm Y) ∈ H
      rwa [D.apply_symm_apply]
    have hx := (a.mem_normalizer_iff X).mp hX _ hy
    change D ⁅X, D.symm Y⁆ ∈ H at hx
    rwa [D.map_lie, D.apply_symm_apply] at hx
  have hH : H.IsCartanSubalgebra := typeADiagonalLieCartan_isCartan
  rw [hH.self_normalizing] at h
  exact h

local instance typeADiagonalCartanInCartan (D : V ≃ₗ⁅ℝ⁆ L) :
    (typeADiagonalCartanIn D).IsCartanSubalgebra := typeADiagonalCartanIn_isCartan D

/-- The bracket with a diagonal matrix acts by the difference of diagonal entries.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
theorem typeADiagonalCartanIn_bracket_entry (D : V ≃ₗ⁅ℝ⁆ L)
    (H : typeADiagonalCartanIn D) (X : V) (p q : J) :
    (D ⁅(H : V), X⁆ : M) p q =
      ((D H.val : M) p p - (D H.val : M) q q) * (D X : M) p q := by
  have hh : (D H.val : M).IsDiag := H.property
  rw [D.map_lie]
  change ((D H.val : M) * (D X : M) - (D X : M) * (D H.val : M)) p q = _
  rw [← hh.diagonal_diag, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  ring

private theorem typeADiagonalCartanIn_iterate_entry (D : V ≃ₗ⁅ℝ⁆ L)
    (H : typeADiagonalCartanIn D) (μ : ℝ) (X : V) (p q : J) (k : ℕ) :
    (D (((LieModule.toEnd ℝ (typeADiagonalCartanIn D) V H - μ • 1) ^ k) X) : M) p q =
      ((D H.val : M) p p - (D H.val : M) q q - μ) ^ k * (D X : M) p q := by
  let T : Module.End ℝ V := LieModule.toEnd ℝ (typeADiagonalCartanIn D) V H - μ • 1
  change (D ((T ^ k) X) : M) p q = _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (D (⁅H.val, (T ^ k) X⁆ - μ • (T ^ k) X) : M) p q = _
    rw [map_sub, map_smul]
    change (D ⁅H.val, (T ^ k) X⁆ : M) p q - μ * (D ((T ^ k) X) : M) p q = _
    rw [typeADiagonalCartanIn_bracket_entry D H, ih, pow_succ']
    ring

set_option backward.isDefEq.respectTransparency false in
/-- Each root is the difference of two distinct diagonal coefficients.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
theorem typeADiagonalCartanIn_root_coordinates [FiniteDimensional ℝ V]
    (D : V ≃ₗ⁅ℝ⁆ L) (α : (typeADiagonalCartanIn D).root) :
    ∃ p q : J, p ≠ q ∧ ∀ H : typeADiagonalCartanIn D,
      α.1 H = (D H.val : M) p p - (D H.val : M) q q := by
  let a := typeADiagonalCartanIn D
  let χ : a → ℝ := α.1
  have hnb : genWeightSpace V χ ≠ ⊥ := α.1.genWeightSpace_ne_bot
  obtain ⟨X, hX, hXne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (genWeightSpace V χ).toSubmodule ≠ ⊥ from fun h ↦
      hnb (LieSubmodule.toSubmodule_injective h))
  have hmat : (D X : M) ≠ 0 := by
    intro h
    apply hXne
    apply D.injective
    apply Subtype.ext
    change (D X : M) = (D 0 : M)
    rw [map_zero]
    exact h
  obtain ⟨p, q, hpq⟩ : ∃ p q, (D X : M) p q ≠ 0 := by
    by_contra! h
    exact hmat (Matrix.ext fun i j ↦ h i j)
  have he (H : a) : χ H = (D H.val : M) p p - (D H.val : M) q q := by
    obtain ⟨k, hk⟩ := (mem_genWeightSpace V χ X).mp hX H
    have h := congrArg (fun Y : V ↦ (D Y : M) p q) hk
    rw [typeADiagonalCartanIn_iterate_entry] at h
    have hz : ((D H.val : M) p p - (D H.val : M) q q - χ H) ^ k = 0 :=
      (mul_eq_zero.mp (by simpa using h)).resolve_right hpq
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)).symm
  refine ⟨p, q, ?_, he⟩
  intro h
  subst q
  apply a.isNonZero_coe_root α
  funext H
  exact (he H).trans (sub_self _)

/-- The diagonal direction for an ordered pair of coordinates.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
def typeADiagonalRootDirection (D : V ≃ₗ⁅ℝ⁆ L) (p q : J) : typeADiagonalCartanIn D := by
  let d : J → ℝ := Pi.single p (1 : ℝ) - Pi.single q 1
  let A : L := ⟨Matrix.diagonal d, by
    change (Matrix.diagonal d).trace = 0
    simp [d, Matrix.trace_diagonal, Finset.sum_sub_distrib, Pi.sub_apply]⟩
  refine ⟨D.symm A, ?_⟩
  change (D (D.symm A) : M).IsDiag
  rw [D.apply_symm_apply]
  exact Matrix.isDiag_diagonal _

/-- The diagonal direction has matrix $E_{pp}-E_{qq}$.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
theorem typeADiagonalRootDirection_matrix (D : V ≃ₗ⁅ℝ⁆ L) (p q : J) :
    (D (typeADiagonalRootDirection D p q).val : M) =
      Matrix.diagonal (Pi.single p (1 : ℝ) - Pi.single q 1) := by
  change (D (D.symm _) : M) = _
  rw [D.apply_symm_apply]

/-- The corresponding difference of coefficients is two.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
theorem typeADiagonalRootDirection_difference (D : V ≃ₗ⁅ℝ⁆ L) (p q : J) (hpq : p ≠ q) :
    let H := typeADiagonalRootDirection D p q
    (D H.val : M) p p - (D H.val : M) q q = 2 := by
  dsimp only
  rw [typeADiagonalRootDirection_matrix]
  norm_num [Pi.sub_apply, hpq, Ne.symm hpq]

private def typeAMatrixRootVector (D : V ≃ₗ⁅ℝ⁆ L) (p q : J) (hpq : p ≠ q) : V :=
  D.symm ⟨Matrix.single p q 1, Matrix.trace_single_eq_of_ne p q 1 hpq⟩

private theorem typeAMatrixRootVector_matrix (D : V ≃ₗ⁅ℝ⁆ L) (p q : J) (hpq : p ≠ q) :
    (D (typeAMatrixRootVector D p q hpq) : M) = Matrix.single p q 1 := by
  simp [typeAMatrixRootVector]

private theorem typeAMatrixRootVector_mem_genWeightSpace
    (D : V ≃ₗ⁅ℝ⁆ L) (p q : J) (hpq : p ≠ q)
    (χ : typeADiagonalCartanIn D → ℝ)
    (hχ : ∀ H, χ H = (D H.val : M) p p - (D H.val : M) q q) :
    typeAMatrixRootVector D p q hpq ∈ genWeightSpace V χ := by
  apply weightSpace_le_genWeightSpace V χ
  apply (mem_weightSpace _ _).mpr
  intro H
  let E := typeAMatrixRootVector D p q hpq
  change ⁅H.val, E⁆ = χ H • E
  apply D.injective
  apply Subtype.ext
  ext i j
  change (D ⁅H.val, E⁆ : M) i j = (D (χ H • E) : M) i j
  rw [typeADiagonalCartanIn_bracket_entry D H, map_smul]
  change ((D H.val : M) i i - (D H.val : M) j j) * (D E : M) i j =
    χ H * (D E : M) i j
  rw [typeAMatrixRootVector_matrix]
  by_cases h : p = i ∧ q = j
  · obtain ⟨rfl, rfl⟩ := h
    rw [hχ]
  · rw [Matrix.single_apply, if_neg h, mul_zero, mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Each ordered pair of distinct coordinates gives a root.

Blueprint: unitary_shimura.type_a_diagonal_lie_cartan
-/
theorem exists_typeADiagonalCartanIn_root_of_pair [FiniteDimensional ℝ V]
    (D : V ≃ₗ⁅ℝ⁆ L) (p q : J) (hpq : p ≠ q) :
    ∃ α : (typeADiagonalCartanIn D).root, ∀ H : typeADiagonalCartanIn D,
      α.1 H = (D H.val : M) p p - (D H.val : M) q q := by
  classical
  let a := typeADiagonalCartanIn D
  let χ (H : a) : ℝ := (D H.val : M) p p - (D H.val : M) q q
  let X := typeAMatrixRootVector D p q hpq
  have hDX : (D X : M) = Matrix.single p q 1 := typeAMatrixRootVector_matrix D p q hpq
  have hXne : X ≠ 0 := by
    intro h
    have he := congrArg (fun Y : V ↦ (D Y : M) p q) h
    simp [hDX] at he
  have hgen : X ∈ genWeightSpace V χ :=
    typeAMatrixRootVector_mem_genWeightSpace D p q hpq χ fun _ ↦ rfl
  let w : Weight ℝ a V := ⟨χ, fun h ↦ hXne (by simpa only [h, LieSubmodule.mem_bot] using hgen)⟩
  have hw : w.IsNonZero := by
    intro h
    have he : χ (typeADiagonalRootDirection D p q) = 0 :=
      congrFun h (typeADiagonalRootDirection D p q)
    exact (two_ne_zero : (2 : ℝ) ≠ 0) ((typeADiagonalRootDirection_difference D p q hpq).symm.trans he)
  exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩, fun _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- In the diagonal trace-zero realization, the coroot of the
difference of the entries in positions `p` and `q` is
$E_{pp}-E_{qq}$.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem typeADiagonalCartanIn_coroot_matrix
    [FiniteDimensional ℝ V] [IsKilling ℝ V] (D : V ≃ₗ⁅ℝ⁆ L)
    (a : LieSubalgebra ℝ V) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a V]
    (hdiag : ∀ X : V, X ∈ a ↔ (D X : M).IsDiag)
    (α : a.root) (p q : J) (hpq : p ≠ q)
    (hα : ∀ H : a, α.1 H = (D H.val : M) p p - (D H.val : M) q q) :
    (D (IsKilling.coroot α.1).val : M) =
      diagonal (Pi.single p (1 : ℝ) - Pi.single q 1) := by
  have ha : a = typeADiagonalCartanIn D := by
    ext X
    exact hdiag X
  subst a
  let H := typeADiagonalRootDirection D p q
  let E := typeAMatrixRootVector D p q hpq
  let F := typeAMatrixRootVector D q p hpq.symm
  have he := typeAMatrixRootVector_mem_genWeightSpace D p q hpq _ hα
  have hf := typeAMatrixRootVector_mem_genWeightSpace D q p hpq.symm
    (-(α.1 : typeADiagonalCartanIn D → ℝ)) (fun T ↦ by
      change -(α.1 T) = _
      rw [hα, neg_sub])
  have hEF : ⁅E, F⁆ = H.val := by
    apply D.injective
    change D ⁅E, F⁆ = D H.val
    rw [D.map_lie]
    apply Subtype.ext
    change (D E : M) * (D F : M) - (D F : M) * (D E : M) = (D H.val : M)
    rw [typeAMatrixRootVector_matrix, typeAMatrixRootVector_matrix, typeADiagonalRootDirection_matrix]
    change _ = diagonal (fun i ↦ (Pi.single p 1 : J → ℝ) i - (Pi.single q 1 : J → ℝ) i)
    simp only [← Matrix.diagonal_sub, Matrix.single_mul_single_same, Matrix.diagonal_single, one_mul]
  have hH : H ∈ corootSpace (α.1 : typeADiagonalCartanIn D → ℝ) :=
    (mem_corootSpace _).mpr (Submodule.subset_span ⟨E, he, F, hf, hEF⟩)
  have htwo : α.1 H = 2 := (hα H).trans (typeADiagonalRootDirection_difference D p q hpq)
  rw [← IsKilling.eq_coroot_of_mem_corootSpace_of_two α.1 hH htwo]
  exact typeADiagonalRootDirection_matrix D p q

end Langlands.RealCoveringGroups
