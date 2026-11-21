import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringModularCharacter
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed

/-! # Unimodularity of real general linear groups -/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator NNReal

namespace Langlands.RealCoveringGroups

/-- A topological group isomorphism preserves the modular character.

Blueprint: unitary_shimura.type_a_general_linear_unimodular
-/
theorem modularCharacter_continuousMulEquiv
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [LocallyCompactSpace G]
    [LocallyCompactSpace H] [T2Space G] [T2Space H] [SecondCountableTopology G]
    (e : G ≃ₜ* H) (g : G) :
    Measure.modularCharacter (e g) = Measure.modularCharacter g :=
  modularCharacter_apply_of_proper_surjective e.toMulEquiv.toMonoidHom
    e.toHomeomorph.isProperMap e.surjective g

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "G" => GL J ℝ

local instance : CompleteSpace (Matrix J J ℝ) := FiniteDimensional.complete ℝ _

theorem locallyCompactSpace_typeAGeneralLinear : LocallyCompactSpace G :=
  Units.isOpenEmbedding_val.locallyCompactSpace

theorem secondCountableTopology_typeAGeneralLinear : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.toIsEmbedding.secondCountableTopology

attribute [local instance] locallyCompactSpace_typeAGeneralLinear
  secondCountableTopology_typeAGeneralLinear

private def inverseTranspose (g : G) : G where
  val := g.invᵀ
  inv := g.valᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.val_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_val, Matrix.transpose_one]

private def inverseTransposeEquiv : G ≃ₜ* G where
  toFun := inverseTranspose
  invFun := inverseTranspose
  left_inv g := Units.ext (Matrix.transpose_transpose g.val)
  right_inv g := Units.ext (Matrix.transpose_transpose g.val)
  map_mul' g h := Units.ext (Matrix.transpose_mul h.inv g.inv)
  continuous_toFun := by
    apply Units.isOpenEmbedding_val.continuous_iff.mpr
    exact (Units.continuous_val.comp continuous_inv).matrix_transpose
  continuous_invFun := by
    apply Units.isOpenEmbedding_val.continuous_iff.mpr
    exact (Units.continuous_val.comp continuous_inv).matrix_transpose

private theorem modularCharacter_diagonal (g : G) (v : J → ℝ)
    (hg : g.val = Matrix.diagonal v) : Measure.modularCharacter g = 1 := by
  have he : inverseTransposeEquiv (J := J) g⁻¹ = g := by
    apply Units.ext
    change g.valᵀ = g.val
    rw [hg, Matrix.diagonal_transpose]
  have h := modularCharacter_continuousMulEquiv inverseTransposeEquiv g⁻¹
  rw [he] at h
  let δ : G →* ℝ≥0 := Measure.modularCharacter
  have hsq : δ g * δ g = 1 := by
    nth_rw 1 [h]
    rw [← map_mul, inv_mul_cancel, map_one]
  apply (mul_self_inj (zero_le : 0 ≤ δ g) (zero_le : 0 ≤ (1 : ℝ≥0))).mp
  simpa only [one_mul] using hsq

private theorem modularCharacter_transvection (t : Matrix.TransvectionStruct J ℝ)
    (g : G) (hg : g.val = t.toMatrix) : Measure.modularCharacter g = 1 := by
  let v (i : J) : ℝ := if i = t.i then -1 else 1
  have hv (i : J) : v i * v i = 1 := by by_cases hi : i = t.i <;> simp [v, hi]
  have hD : Matrix.diagonal v * Matrix.diagonal v = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [hv] using (Matrix.diagonal_one : Matrix.diagonal (1 : J → ℝ) = 1)
  let D : G := ⟨Matrix.diagonal v, Matrix.diagonal v, hD, hD⟩
  have hc : Matrix.diagonal v * t.toMatrix = t.inv.toMatrix * Matrix.diagonal v := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.TransvectionStruct.toMatrix,
      Matrix.TransvectionStruct.inv, Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    by_cases h : t.i = i ∧ t.j = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [t.hij, Ne.symm t.hij, v]
    · simp only [h, if_false, add_zero]
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij]
  apply modularCharacter_eq_one_of_conjugate_inv g D
  apply (mul_left_inj g).mp
  rw [inv_mul_cancel, MulAut.conj_apply]
  apply Units.ext
  change Matrix.diagonal v * g.val * Matrix.diagonal v * g.val = 1
  rw [hg, hc, Matrix.mul_assoc t.inv.toMatrix, hD, Matrix.mul_one, Matrix.TransvectionStruct.inv_mul]

/-- Every finite real general linear group has trivial modular character.

Blueprint: unitary_shimura.type_a_general_linear_unimodular
-/
theorem modularCharacter_typeAGeneralLinear_eq_one (g : G) :
    Measure.modularCharacter g = 1 := by
  let P (M : Matrix J J ℝ) := ∀ h : G, h.val = M → Measure.modularCharacter h = 1
  have hP : P g.val := by
    refine diagonal_transvection_induction_of_det_ne_zero P g.val g.det_ne_zero ?_ ?_ ?_
    · intro v _ h hh
      exact modularCharacter_diagonal h v hh
    · intro t h hh
      exact modularCharacter_transvection t h hh
    · intro A B hA hB PA PB h hh
      let a := Matrix.GeneralLinearGroup.mkOfDetNeZero A hA
      let b := Matrix.GeneralLinearGroup.mkOfDetNeZero B hB
      have hab : h = a * b := Units.ext hh
      rw [hab, map_mul, PA a rfl, PB b rfl, one_mul]
  exact hP g rfl

end Langlands.RealCoveringGroups
