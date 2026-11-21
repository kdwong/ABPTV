import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # The orthogonal subgroup of the general linear group -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

set_option quotPrecheck false

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "O" => Matrix.orthogonalGroup J ℝ
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)

/-- An orthogonal matrix is a matrix unit with inverse its transpose.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
def typeAOrthogonalToGeneralLinear (J : Type*) [Fintype J] [DecidableEq J] :
    Matrix.orthogonalGroup J ℝ →* Matrix.GeneralLinearGroup J ℝ where
  toFun g := ⟨g.val, g.valᵀ, (Matrix.mem_orthogonalGroup_iff J ℝ).mp g.property,
    (Matrix.mem_orthogonalGroup_iff' J ℝ).mp g.property⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

/-- The orthogonal subgroup inside the general linear group.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
def typeAGeneralLinearOrthogonalSubgroup (J : Type*) [Fintype J] [DecidableEq J] :
    Subgroup (Matrix.GeneralLinearGroup J ℝ) := (typeAOrthogonalToGeneralLinear J).range

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "d" => (GeneralLinearGroup.det.comp (K).subtype)

/-- Membership is exactly orthogonality of the underlying matrix.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem mem_typeAGeneralLinearOrthogonalSubgroup (g : GL) : g ∈ K ↔ (g : M) ∈ O := by
  constructor
  · rintro ⟨k, rfl⟩
    exact k.property
  · intro hg
    exact ⟨⟨g.val, hg⟩, Units.ext rfl⟩

/-- The standard special orthogonal inclusion into the determinant
kernel of the orthogonal subgroup.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
def typeASpecialOrthogonalToDeterminantKernel : SO →* (d).ker := by
  let i := (SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup J ℝ →* GL).comp
    (specialOrthogonalToSpecialLinear J)
  let iK : SO →* K := i.codRestrict K fun g ↦
    (mem_typeAGeneralLinearOrthogonalSubgroup (i g)).mpr
      (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1
  exact iK.codRestrict (d).ker (fun g ↦ SpecialLinearGroup.coeToGL_det
    (specialOrthogonalToSpecialLinear J g))

/-- Every orthogonal matrix of determinant one is in the image of the
standard special orthogonal inclusion.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem typeASpecialOrthogonalToDeterminantKernel_surjective :
    Function.Surjective (typeASpecialOrthogonalToDeterminantKernel (J := J)) := by
  intro g
  have hg := (mem_typeAGeneralLinearOrthogonalSubgroup g.val.val).mp g.val.property
  have hd := congrArg Units.val g.property
  change (g.val.val : M).det = 1 at hd
  let s : SO := ⟨(g.val.val : M), Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hg, hd⟩⟩
  exact ⟨s, Subtype.ext (Subtype.ext (Units.ext rfl))⟩

/-- The determinant kernel in the orthogonal subgroup has finite index
because the determinant takes only the values one and minus one.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem finiteIndex_typeAOrthogonalDeterminantKernel : (d).ker.FiniteIndex := by
  have himage : ((d).range : Set ℝˣ) ⊆ {1, -1} := by
    rintro a ⟨k, rfl⟩
    have hk := (mem_typeAGeneralLinearOrthogonalSubgroup k.val).mp k.property
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff J ℝ).mp hk)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    rcases mul_self_eq_one_iff.mp h with h₁ | h₂
    · exact Set.mem_insert_iff.mpr (Or.inl (Units.ext h₁))
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Units.ext h₂))
  have hfin : ((d).range : Set ℝˣ).Finite :=
    ((Set.finite_singleton (-1 : ℝˣ)).insert 1).subset himage
  let : Finite (d).range := hfin.to_subtype
  let : Finite (K ⧸ (d).ker) :=
    Finite.of_injective _ (QuotientGroup.quotientKerEquivRange d).injective
  exact ⟨Subgroup.index_ne_zero_of_finite⟩

end Langlands.RealCoveringGroups
