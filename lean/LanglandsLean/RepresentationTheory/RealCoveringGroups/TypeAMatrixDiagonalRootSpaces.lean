import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalCartan

/-! # Root spaces of the full real matrix Lie algebra -/

noncomputable section

open Matrix LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J V : Type*} [Fintype J] [DecidableEq J] [LieRing V] [LieAlgebra ℝ V]

local notation "M" => Matrix J J ℝ
local notation "a[" D "]" => ((typeAMatrixDiagonalCartan J).comap (D).toLieHom)

local instance transportedDiagonalIsCartan (D : V ≃ₗ⁅ℝ⁆ M) : (a[D]).IsCartanSubalgebra :=
  typeAMatrixDiagonalCartan_comap_isCartan D

private theorem transported_bracket_entry (D : V ≃ₗ⁅ℝ⁆ M) (H : a[D]) (X : V) (i j : J) :
    D ⁅H.val, X⁆ i j = (D H.val i i - D H.val j j) * D X i j := by
  rw [D.map_lie]
  exact typeAMatrixDiagonal_bracket_entry
    (⟨D H.val, H.property⟩ : typeAMatrixDiagonalCartan J) (D X) i j

private theorem transported_iterate_entry (D : V ≃ₗ⁅ℝ⁆ M)
    (H : a[D]) (t : ℝ) (X : V) (i j : J) (n : ℕ) :
    D (((LieModule.toEnd ℝ a[D] V H - t • 1) ^ n) X) i j =
      (D H.val i i - D H.val j j - t) ^ n * D X i j := by
  let T : Module.End ℝ V := LieModule.toEnd ℝ a[D] V H - t • 1
  change D ((T ^ n) X) i j = _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change D (⁅H.val, (T ^ n) X⁆ - t • (T ^ n) X) i j = _
    rw [map_sub, map_smul]
    change D ⁅H.val, (T ^ n) X⁆ i j - t * D ((T ^ n) X) i j = _
    rw [transported_bracket_entry D H, ih, pow_succ']
    ring

set_option backward.isDefEq.respectTransparency false in
/-- In diagonal coordinates the generalized weight space is determined
by the weights of the nonzero entries.

Blueprint: unitary_shimura.type_a_matrix_diagonal_root_spaces
-/
theorem mem_typeAMatrixDiagonal_genWeightSpace_iff
    (D : V ≃ₗ⁅ℝ⁆ M) (χ : a[D] → ℝ) (X : V) :
    X ∈ genWeightSpace V χ ↔
      ∀ i j, D X i j ≠ 0 → ∀ H : a[D], χ H = D H.val i i - D H.val j j := by
  constructor
  · intro hX i j hij H
    obtain ⟨n, hn⟩ := (mem_genWeightSpace V χ X).mp hX H
    have h := congrArg (fun Y : V ↦ D Y i j) hn
    rw [transported_iterate_entry, map_zero, Matrix.zero_apply] at h
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_right hij))).symm
  · intro h
    apply weightSpace_le_genWeightSpace V χ
    apply (mem_weightSpace _ _).mpr
    intro H
    apply D.injective
    ext i j
    change D ⁅H.val, X⁆ i j = D (χ H • X) i j
    rw [transported_bracket_entry, map_smul]
    change (D H.val i i - D H.val j j) * D X i j = χ H * D X i j
    by_cases hz : D X i j = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [h i j hz H]

private def diagonalUnit (D : V ≃ₗ⁅ℝ⁆ M) (i : J) : a[D] :=
  ⟨D.symm (Matrix.diagonal (Pi.single i 1)), by
    change (D (D.symm (Matrix.diagonal (Pi.single i 1)))).IsDiag
    rw [D.apply_symm_apply]
    exact Matrix.isDiag_diagonal _⟩

private theorem diagonalUnit_entry (D : V ≃ₗ⁅ℝ⁆ M) (i j : J) :
    D (diagonalUnit D i).val j j = (Pi.single i (1 : ℝ) : J → ℝ) j := by
  change (D (D.symm (Matrix.diagonal (Pi.single i 1)))) j j = _
  rw [D.apply_symm_apply, Matrix.diagonal_apply_eq]

/-- Distinct ordered diagonal coordinate pairs determine distinct root forms. -/
theorem typeAMatrixDiagonal_difference_pair_eq (D : V ≃ₗ⁅ℝ⁆ M) {i j p q : J} (hij : i ≠ j)
    (he : ∀ H : a[D], D H.val i i - D H.val j j = D H.val p p - D H.val q q) :
    i = p ∧ j = q := by
  have hp : i = p := by
    by_contra hn
    have h := he (diagonalUnit D i)
    simp only [diagonalUnit_entry, Pi.single_eq_same] at h
    have hj : (Pi.single i (1 : ℝ) : J → ℝ) j = 0 := Pi.single_eq_of_ne hij.symm 1
    have hp : (Pi.single i (1 : ℝ) : J → ℝ) p = 0 := Pi.single_eq_of_ne (Ne.symm hn) 1
    rw [hj, hp] at h
    by_cases hq : q = i
    · subst q
      norm_num at h
    · rw [Pi.single_eq_of_ne hq] at h
      norm_num at h
  subst p
  refine ⟨rfl, ?_⟩
  by_contra hn
  have h := he (diagonalUnit D j)
  simp only [diagonalUnit_entry, Pi.single_eq_same, Pi.single_eq_of_ne hij,
    Pi.single_eq_of_ne (Ne.symm hn)] at h
  norm_num at h

set_option backward.isDefEq.respectTransparency false in
/-- Every root of the transported diagonal Cartan is a difference of
distinct diagonal coordinates.

Blueprint: unitary_shimura.type_a_matrix_diagonal_root_spaces
-/
theorem typeAMatrixDiagonal_root_coordinates [FiniteDimensional ℝ V]
    (D : V ≃ₗ⁅ℝ⁆ M) (α : (a[D]).root) :
    ∃ i j : J, i ≠ j ∧ ∀ H : a[D], α.1 H = D H.val i i - D H.val j j := by
  let χ : a[D] → ℝ := α.1
  have hnb : genWeightSpace V χ ≠ ⊥ := α.1.genWeightSpace_ne_bot
  obtain ⟨X, hX, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (genWeightSpace V χ).toSubmodule ≠ ⊥ from fun h ↦
      hnb (LieSubmodule.toSubmodule_injective h))
  have hx' : D X ≠ 0 := fun h ↦ hx (D.injective (h.trans (map_zero D).symm))
  obtain ⟨i, j, hij⟩ : ∃ i j, D X i j ≠ 0 := by
    by_contra! h
    exact hx' (Matrix.ext fun p q ↦ h p q)
  have he := (mem_typeAMatrixDiagonal_genWeightSpace_iff D χ X).mp hX i j hij
  refine ⟨i, j, ?_, he⟩
  rintro rfl
  apply (a[D]).isNonZero_coe_root α
  exact funext fun H ↦ (he H).trans (sub_self _)

set_option backward.isDefEq.respectTransparency false in
/-- Each difference of distinct coordinates is a root, with the
corresponding matrix unit in its root space.

Blueprint: unitary_shimura.type_a_matrix_diagonal_root_spaces
-/
theorem exists_typeAMatrixDiagonal_root_of_pair [FiniteDimensional ℝ V]
    (D : V ≃ₗ⁅ℝ⁆ M) (i j : J) (hij : i ≠ j) :
    ∃ α : (a[D]).root, ∀ H : a[D], α.1 H = D H.val i i - D H.val j j := by
  classical
  let χ (H : a[D]) := D H.val i i - D H.val j j
  let X := D.symm (Matrix.single i j 1)
  have hDX : D X = Matrix.single i j 1 := D.apply_symm_apply _
  have hX : X ∈ genWeightSpace V χ := by
    apply (mem_typeAMatrixDiagonal_genWeightSpace_iff D χ X).mpr
    intro p q hpq H
    rw [hDX, Matrix.single_apply] at hpq
    split at hpq
    · obtain ⟨rfl, rfl⟩ := ‹i = p ∧ j = q›
      rfl
    · exact (hpq rfl).elim
  have hXne : X ≠ 0 := fun h ↦ by
    have he := congrArg (fun Y : V ↦ D Y i j) h
    simp [hDX] at he
  let w : Weight ℝ a[D] V := ⟨χ, fun h ↦ hXne (by simpa only [h, LieSubmodule.mem_bot] using hX)⟩
  have hw : w.IsNonZero := by
    intro h
    have he : χ (diagonalUnit D i) = 0 := congrFun h (diagonalUnit D i)
    simp [χ, diagonalUnit_entry, Pi.single_eq_of_ne hij.symm] at he
  exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩, fun _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The root space of a coordinate difference is the inverse image of
the corresponding matrix line.

Blueprint: unitary_shimura.type_a_matrix_diagonal_root_spaces
-/
theorem mem_typeAMatrixDiagonal_rootSpace_iff
    (D : V ≃ₗ⁅ℝ⁆ M) (i j : J) (hij : i ≠ j) (X : V) :
    X ∈ rootSpace (a[D]) (fun H ↦ D H.val i i - D H.val j j) ↔
      ∃ c : ℝ, D X = Matrix.single i j c := by
  rw [mem_typeAMatrixDiagonal_genWeightSpace_iff]
  constructor
  · intro h
    refine ⟨D X i j, Matrix.ext fun p q ↦ ?_⟩
    by_cases hpq : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := hpq
      simp
    · have hz : D X p q = 0 := by
        by_contra hn
        exact hpq (typeAMatrixDiagonal_difference_pair_eq D hij (h p q hn))
      simp [Matrix.single_apply, hpq, hz]
  · rintro ⟨c, hc⟩ p q hn H
    rw [hc, Matrix.single_apply] at hn
    split at hn
    · obtain ⟨rfl, rfl⟩ := ‹i = p ∧ j = q›
      rfl
    · exact (hn rfl).elim

end Langlands.RealCoveringGroups
