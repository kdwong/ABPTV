import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalCartan
import Mathlib.Algebra.Lie.Semisimple.Defs

/-! # The central solvable radical of the full real matrix Lie algebra -/

noncomputable section

open Matrix LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J V : Type*} [Fintype J] [DecidableEq J] [LieRing V] [LieAlgebra ℝ V]

local notation "M" => Matrix J J ℝ

private theorem mem_lieIdeal_of_scaled (I : LieIdeal ℝ V) {c : ℝ} (hc : c ≠ 0)
    {X : V} (hX : c • X ∈ I) : X ∈ I := by
  change X ∈ I.toSubmodule
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using I.smul_mem c⁻¹ hX

private theorem diagonal_lie_single (H : typeAMatrixDiagonalCartan J) (i j : J) :
    ⁅H.val, Matrix.single i j (1 : ℝ)⁆ =
      (H.val i i - H.val j j) • Matrix.single i j (1 : ℝ) := by
  ext p q
  rw [typeAMatrixDiagonal_bracket_entry, Matrix.smul_apply, smul_eq_mul]
  by_cases hpq : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := hpq
    rfl
  · simp [hpq]

private theorem single_not_mem_solvable (D : V ≃ₗ⁅ℝ⁆ M) (I : LieIdeal ℝ V)
    [IsSolvable I] (i j : J) (hij : i ≠ j) :
    D.symm (Matrix.single i j 1) ∉ I := by
  let E : M := Matrix.single i j 1
  let F : M := Matrix.single j i 1
  let d : J → ℝ := Pi.single i 1 - Pi.single j 1
  let H : typeAMatrixDiagonalCartan J := ⟨Matrix.diagonal d, Matrix.isDiag_diagonal _⟩
  have hEF : ⁅E, F⁆ = H.val := by
    change E * F - F * E = Matrix.diagonal d
    simp only [E, F, Matrix.single_mul_single_same, one_mul]
    change Matrix.single i i 1 - Matrix.single j j 1 =
      Matrix.diagonal (fun k : J ↦ (Pi.single i (1 : ℝ) : J → ℝ) k - (Pi.single j 1 : J → ℝ) k)
    simpa only [Matrix.diagonal_single] using
      (Matrix.diagonal_sub (Pi.single i (1 : ℝ)) (Pi.single j 1))
  have hHE : ⁅H.val, E⁆ = (2 : ℝ) • E := by
    have hval : H.val i i - H.val j j = 2 := by
      norm_num [H, d, Pi.sub_apply, hij, hij.symm]
    simpa only [hval] using diagonal_lie_single H i j
  have hHF : ⁅H.val, F⁆ = (-2 : ℝ) • F := by
    have hval : H.val j j - H.val i i = -2 := by
      norm_num [H, d, Pi.sub_apply, hij, hij.symm]
    simpa only [hval] using diagonal_lie_single H j i
  let x := D.symm E
  let y := D.symm F
  let z := D.symm H.val
  have hxy : ⁅x, y⁆ = z := by
    simpa only [LieEquiv.map_lie] using congrArg D.symm hEF
  have hzx : ⁅z, x⁆ = (2 : ℝ) • x := by
    simpa only [LieEquiv.map_lie, map_smul] using congrArg D.symm hHE
  have hzy : ⁅z, y⁆ = (-2 : ℝ) • y := by
    simpa only [LieEquiv.map_lie, map_smul] using congrArg D.symm hHF
  intro hx
  have hz : z ∈ I := hxy ▸ lie_mem_left ℝ V I x y hx
  have hy₂ : (-2 : ℝ) • y ∈ I := hzy ▸ lie_mem_left ℝ V I z y hz
  have hy : y ∈ I := mem_lieIdeal_of_scaled I (by norm_num) hy₂
  let x₀ : I := ⟨x, hx⟩
  let y₀ : I := ⟨y, hy⟩
  let z₀ : I := ⟨z, hz⟩
  have hxy₀ : ⁅x₀, y₀⁆ = z₀ := Subtype.ext hxy
  have hzx₀ : ⁅z₀, x₀⁆ = (2 : ℝ) • x₀ := Subtype.ext hzx
  have hzy₀ : ⁅z₀, y₀⁆ = (-2 : ℝ) • y₀ := Subtype.ext hzy
  have hall (n : ℕ) :
      x₀ ∈ derivedSeries ℝ I n ∧ y₀ ∈ derivedSeries ℝ I n ∧ z₀ ∈ derivedSeries ℝ I n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases ih with ⟨hx', hy', hz'⟩
      simp only [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      refine ⟨mem_lieIdeal_of_scaled _ (c := (2 : ℝ)) (by norm_num) ?_,
        mem_lieIdeal_of_scaled _ (c := (-2 : ℝ)) (by norm_num) ?_, ?_⟩
      · rw [← hzx₀]
        exact LieSubmodule.lie_mem_lie hz' hx'
      · rw [← hzy₀]
        exact LieSubmodule.lie_mem_lie hz' hy'
      · rw [← hxy₀]
        exact LieSubmodule.lie_mem_lie hx' hy'
  obtain ⟨n, hn⟩ := IsSolvable.solvable ℝ I
  have hx₀ := (hall n).1
  rw [hn, LieSubmodule.mem_bot] at hx₀
  have he : E = 0 := by
    have h := congrArg (fun v : I ↦ D v.val) hx₀
    simpa only [x₀, x, D.apply_symm_apply, Submodule.coe_zero, map_zero] using h
  have heij := congrArg (fun X : M ↦ X i j) he
  simp [E] at heij

private def diagonalMatrixUnit (i : J) : typeAMatrixDiagonalCartan J :=
  ⟨Matrix.diagonal (Pi.single i 1), Matrix.isDiag_diagonal _⟩

private theorem diagonal_bracket_projection (i j : J) (hij : i ≠ j) (X : M) :
    let Y := ⁅(diagonalMatrixUnit i).val, ⁅(diagonalMatrixUnit j).val, X⁆⁆
    Y + ⁅(diagonalMatrixUnit i).val, Y⁆ = Matrix.single i j ((-2 : ℝ) * X i j) := by
  dsimp only
  ext p q
  simp only [Matrix.add_apply, typeAMatrixDiagonal_bracket_entry (diagonalMatrixUnit i),
    typeAMatrixDiagonal_bracket_entry (diagonalMatrixUnit j)]
  simp only [diagonalMatrixUnit, Matrix.diagonal_apply_eq, Matrix.single_apply]
  by_cases hp : p = i
  · subst p
    by_cases hq : q = j
    · subst q
      simp [hij, hij.symm] <;> ring
    · simp [Pi.single_apply, hij, hq, Ne.symm hq]
  · by_cases hq : q = i
    · subst q
      by_cases hpj : p = j <;> simp [Pi.single_apply, hij, hij.symm, hp, Ne.symm hp, hpj]
    · simp [Pi.single_apply, hp, Ne.symm hp, hq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A real Lie algebra isomorphic to the full matrix Lie algebra has
central solvable radical.

Blueprint: unitary_shimura.type_a_matrix_central_radical
-/
theorem typeAMatrix_hasCentralRadical_of_lieEquiv [FiniteDimensional ℝ V]
    (D : V ≃ₗ⁅ℝ⁆ M) : HasCentralRadical ℝ V := by
  apply hasCentralRadical_of_radical_le
  let I := radical ℝ V
  intro X hX
  have hd : (D X).IsDiag := by
    intro i j hij
    by_contra hn
    let p := D.symm (diagonalMatrixUnit i).val
    let q := D.symm (diagonalMatrixUnit j).val
    let Y := ⁅p, ⁅q, X⁆⁆
    have hY : Y ∈ I := I.lie_mem (I.lie_mem hX)
    have hZ : Y + ⁅p, Y⁆ ∈ I := I.add_mem hY (I.lie_mem hY)
    have he := congrArg D.symm (diagonal_bracket_projection i j hij (D X))
    simp only [map_add, LieEquiv.map_lie, D.symm_apply_apply] at he
    have hmem : D.symm (Matrix.single i j ((-2 : ℝ) * D X i j)) ∈ I := he ▸ hZ
    have hs : D.symm (Matrix.single i j ((-2 : ℝ) * D X i j)) =
        ((-2 : ℝ) * D X i j) • D.symm (Matrix.single i j 1) := by
      rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs] at hmem
    exact single_not_mem_solvable D I i j hij
      (mem_lieIdeal_of_scaled I (mul_ne_zero (by norm_num) hn) hmem)
  have heq (i j : J) : D X i i - D X j j = 0 := by
    by_cases hij : i = j
    · subst j
      exact sub_self _
    · by_contra hn
      let Z := D.symm (Matrix.single i j 1)
      have hZ : ⁅X, Z⁆ ∈ I := lie_mem_left ℝ V I X Z hX
      have h := congrArg D.symm
        (diagonal_lie_single (⟨D X, hd⟩ : typeAMatrixDiagonalCartan J) i j)
      simp only [LieEquiv.map_lie, map_smul, D.symm_apply_apply] at h
      exact single_not_mem_solvable D I i j hij (mem_lieIdeal_of_scaled I hn (h ▸ hZ))
  apply (mem_maxTrivSubmodule ℝ V V X).mpr
  intro Y
  rw [← lie_skew, neg_eq_zero]
  apply D.injective
  change D ⁅X, Y⁆ = D (0 : V)
  rw [D.map_lie, map_zero]
  ext i j
  exact (typeAMatrixDiagonal_bracket_entry ⟨D X, hd⟩ (D Y) i j).trans
    (by rw [heq, zero_mul]; rfl)

end Langlands.RealCoveringGroups
