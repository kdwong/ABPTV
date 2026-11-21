import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitNormalizer

/-! # Signed Weyl images of the standard orthogonal quarter rotations -/

noncomputable section

open Matrix Equiv

namespace Langlands.RealCoveringGroups

variable {P Q U V : Type*} [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
  [DecidableEq P] [DecidableEq Q] [DecidableEq U] [DecidableEq V]

private theorem quarterPlane_entries {J L : Type*}
    [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
    (q : Fin 2 ⊕ L ≃ J) (reverse : Bool) (i j : J) :
    (typeACompactPlaneRotation q ((if reverse then -1 else 1) * (Real.pi / 2))).val i j =
      if i = swap (q (.inl 0)) (q (.inl 1)) j then
        (((if j = q (.inl (if reverse then 1 else 0)) then (-1 : ℤˣ) else 1) : ℤ) : ℝ)
      else 0 := by
  obtain ⟨i, rfl⟩ := q.surjective i
  obtain ⟨j, rfl⟩ := q.surjective j
  have hswap : swap (q (.inl 0)) (q (.inl 1)) (q j) =
      q (swap (Sum.inl 0) (Sum.inl 1) j) := by
    simp only [Equiv.swap_apply_def, Equiv.apply_eq_iff_eq]
    split_ifs <;> rfl
  rw [typeACompactPlaneRotation_matrix, Matrix.submatrix_apply,
    q.symm_apply_apply, q.symm_apply_apply, hswap]
  simp only [Equiv.apply_eq_iff_eq]
  rcases i with i | i <;> rcases j with j | j <;> cases reverse <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    norm_num [sl2Rotation, Matrix.one_apply, Equiv.swap_apply_def,
      Real.cos_pi_div_two, Real.sin_pi_div_two] <;> simp [reduceCtorEq]

private theorem halfPlane_entries {J L : Type*}
    [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
    (q : Fin 2 ⊕ L ≃ J) (i j : J) :
    (typeACompactPlaneRotation q Real.pi).val i j =
      if i = j then
        (((if j = q (.inl 0) ∨ j = q (.inl 1) then (-1 : ℤˣ) else 1) : ℤ) : ℝ) else 0 := by
  obtain ⟨i, rfl⟩ := q.surjective i
  obtain ⟨j, rfl⟩ := q.surjective j
  rw [typeACompactPlaneRotation_matrix, sl2Rotation_pi, Matrix.submatrix_apply,
    q.symm_apply_apply, q.symm_apply_apply]
  simp only [Equiv.apply_eq_iff_eq]
  rcases i with i | i <;> rcases j with j | j <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    norm_num [Matrix.one_apply] <;> simp [reduceCtorEq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Matched quarter rotations represent a shared transposition. The two
shared signs are negative precisely when the orientations are opposite.

Blueprint: unitary_shimura.orthogonal_quarter_turn_weyl
-/
theorem exists_orthogonalPairedPlaneRotation_quarter_weyl (e : Q ↪ P)
    (p : Fin 2 ⊕ U ≃ P) (q : Fin 2 ⊕ V ≃ Q)
    (h₀ : p (.inl 0) = e (q (.inl 0))) (h₁ : p (.inl 1) = e (q (.inl 1)))
    (reverse : Bool) :
    ∃ n : orthogonalProductSplitNormalizer e,
      n.val = orthogonalPairedPlaneRotation p q (if reverse then -1 else 1) (Real.pi / 2) ∧
      orthogonalProductSplitWeylAction e n =
        ⟨(if reverse then (fun j ↦ if j = q (.inl 0) ∨ j = q (.inl 1) then -1 else 1)
          else 1), swap (q (.inl 0)) (q (.inl 1))⟩ := by
  let x := q (.inl 0)
  let y := q (.inl 1)
  have hxy : x ≠ y := q.injective.ne (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h))
  let σ := swap x y
  let d (j : Q) : ℤˣ := if j = x then -1 else 1
  let c (j : Q) : ℤˣ := if j = (if reverse then y else x) then -1 else 1
  let g := orthogonalPairedPlaneRotation p q (if reverse then -1 else 1) (Real.pi / 2)
  have hswap (j : Q) :
      swap (p (.inl 0)) (p (.inl 1)) (e j) = e (σ j) := by
    rw [h₀, h₁]
    simp only [σ, x, y, Equiv.swap_apply_def, e.injective.eq_iff]
    split_ifs <;> rfl
  have hpos (i : P) (j : Q) :
      g.1.val i (e j) = if i = e (σ j) then ((d j : ℤ) : ℝ) else 0 := by
    have h := quarterPlane_entries p false i (e j)
    simp only [Bool.false_eq_true, if_false, one_mul] at h
    rw [hswap, h₀] at h
    change (typeACompactPlaneRotation p (Real.pi / 2)).val i (e j) = _
    by_cases hj : j = q (.inl 0) <;> simpa [d, x, hj, e.injective.eq_iff] using h
  have hneg (i j : Q) : g.2.val i j = if i = σ j then ((c j : ℤ) : ℝ) else 0 := by
    have h := quarterPlane_entries q reverse i j
    change (typeACompactPlaneRotation q ((if reverse then -1 else 1) * (Real.pi / 2))).val i j = _
    cases reverse
    · by_cases hj : j = q (.inl 0) <;> simpa [σ, c, x, y, hj] using h
    · by_cases hj : j = q (.inl 1) <;> simpa [σ, c, x, y, hj] using h
  let n : orthogonalProductSplitNormalizer e :=
    ⟨g, (orthogonalProduct_mem_splitNormalizer_iff e g).mpr ⟨σ, d, c, hpos, hneg⟩⟩
  refine ⟨n, rfl, ?_⟩
  rw [orthogonalProductSplitWeylAction_eq_of_signedColumns e n σ d c hpos hneg]
  apply SemidirectProduct.ext
  · funext j
    change d (σ.symm j) * c (σ.symm j) =
      (if reverse then (fun j ↦ if j = x ∨ j = y then (-1 : ℤˣ) else 1) else 1) j
    by_cases hx : j = x
    · subst j
      cases reverse <;> simp [σ, d, c, hxy, hxy.symm]
    · by_cases hy : j = y
      · subst j
        cases reverse <;> simp [σ, d, c, hxy, hxy.symm]
      · have hσ : σ.symm j = j := by
          rw [show σ.symm = σ from Equiv.symm_swap x y]
          exact Equiv.swap_apply_of_ne_of_ne hx hy
        rw [hσ]
        cases reverse <;> simp [d, c, hx, hy]
  · rfl

omit [Fintype V] [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A doubled rotation in a plane with exactly one shared coordinate
represents the sign change at that coordinate at the quarter parameter.

Blueprint: unitary_shimura.orthogonal_quarter_turn_weyl
-/
theorem exists_orthogonalDoubledPlaneRotation_quarter_weyl (e : Q ↪ P)
    (p : Fin 2 ⊕ U ≃ P) (a : Q) (ha : p (.inl 1) = e a)
    (h₀ : p (.inl 0) ∉ Set.range e) :
    ∃ n : orthogonalProductSplitNormalizer e,
      n.val = orthogonalDoubledPlaneRotation (Q := Q) p (Real.pi / 2) ∧
      orthogonalProductSplitWeylAction e n = ⟨Pi.mulSingle a (-1 : ℤˣ), 1⟩ := by
  let g := orthogonalDoubledPlaneRotation (Q := Q) p (Real.pi / 2)
  let d : Q → ℤˣ := Pi.mulSingle a (-1 : ℤˣ)
  have hpos (i : P) (j : Q) : g.1.val i (e j) = if i = e j then ((d j : ℤ) : ℝ) else 0 := by
    have hn : e j ≠ p (.inl 0) := fun h ↦ h₀ ⟨j, h⟩
    have hangle : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    change (typeACompactPlaneRotation p (2 * (Real.pi / 2))).val i (e j) = _
    rw [hangle, halfPlane_entries, ha]
    by_cases hj : j = a <;> simp [hn, e.injective.eq_iff, d, hj]
  have hneg (i j : Q) : g.2.val i j = if i = j then (((1 : ℤˣ) : ℤ) : ℝ) else 0 := by
    change (1 : Matrix Q Q ℝ) i j = _
    simp [Matrix.one_apply]
  let n : orthogonalProductSplitNormalizer e :=
    ⟨g, (orthogonalProduct_mem_splitNormalizer_iff e g).mpr
      ⟨1, d, 1, hpos, hneg⟩⟩
  refine ⟨n, rfl, ?_⟩
  rw [orthogonalProductSplitWeylAction_eq_of_signedColumns e n 1 d 1 hpos hneg]
  apply SemidirectProduct.ext
  · funext j
    change d j * (1 : ℤˣ) = d j
    exact mul_one _
  · rfl

end Langlands.RealCoveringGroups
