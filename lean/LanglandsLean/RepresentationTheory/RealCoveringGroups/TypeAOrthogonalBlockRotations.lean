import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum

/-! # Plane weights of orthogonal block-invariant functionals -/

noncomputable section

open Matrix Module
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley
set_option quotPrecheck false

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]

local notation "M" => Matrix J J ℝ
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "ιₛ" => ((GeneralLinearGroup.det.comp (K).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := J)))

set_option backward.isDefEq.respectTransparency false in
private theorem planeRotation_mem_block_of_entries (A : Finset J) (e : Fin 2 ⊕ β ≃ J) (t : ℝ)
    (h : ∀ i j : Fin 2, ¬ (e (.inl i) ∈ A ↔ e (.inl j) ∈ A) → (sl2Rotation t).val i j = 0) :
    ιₛ (typeACompactPlaneRotation e t) ∈ typeAOrthogonalBlockSubgroup A := by
  apply (mem_typeAOrthogonalBlockSubgroup_iff _ _).mpr
  intro x y hxy
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  change (typeACompactPlaneRotation e t).val (e x) (e y) = 0
  rw [typeACompactPlaneRotation_matrix, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  rcases x with i | i <;> rcases y with j | j
  · exact h i j hxy
  · rfl
  · rfl
  · exact Matrix.one_apply_ne (fun he ↦ hxy (by rw [he]))

/-- Every standard coordinate-plane half turn belongs to the actual
orthogonal block subgroup.

Blueprint: unitary_shimura.type_a_orthogonal_block_rotation_weights
-/
theorem typeACompactPlaneHalfTurn_mem_block (A : Finset J) (e : Fin 2 ⊕ β ≃ J) :
    ιₛ (typeACompactPlaneRotation e Real.pi) ∈ typeAOrthogonalBlockSubgroup A := by
  apply planeRotation_mem_block_of_entries
  intro i j hij
  have he : i ≠ j := fun he ↦ hij (by rw [he])
  rw [sl2Rotation_pi]
  change -(1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0
  rw [Matrix.one_apply_ne he, neg_zero]

/-- A standard plane rotation belongs to the block subgroup whenever
its two directions occupy the same block.

Blueprint: unitary_shimura.type_a_orthogonal_block_rotation_weights
-/
theorem typeACompactPlaneRotation_mem_block_of_same_block
    (A : Finset J) (e : Fin 2 ⊕ β ≃ J)
    (he : e (.inl 0) ∈ A ↔ e (.inl 1) ∈ A) (t : ℝ) :
    ιₛ (typeACompactPlaneRotation e t) ∈ typeAOrthogonalBlockSubgroup A := by
  apply planeRotation_mem_block_of_entries
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij Iff.rfl).elim
  · exact (hij he).elim
  · exact (hij he.symm).elim
  · exact (hij Iff.rfl).elim

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A nonzero evaluation of a block-invariant functional forces the
imaginary rotation weight to be even. On a plane lying wholly in one
coordinate block the weight vanishes.

Blueprint: unitary_shimura.type_a_orthogonal_block_rotation_weights
-/
theorem typeABlockInvariant_planeWeight
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO V)
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ) hV ρ)
    (A : Finset J) (l : V →ₗ[ℂ] ℂ)
    (hl : ∀ k : SO, ιₛ k ∈ typeAOrthogonalBlockSubgroup A → ∀ v : V, l (ρ k v) = l v)
    (e : Fin 2 ⊕ β ≃ J) (v : V) (hv : l v ≠ 0) (z : ℂ)
    (hz : imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation e)
        (typeACompactPlaneRotation_zero e)) v = z • v) :
    (∃ m : ℤ, z = 2 * (m : ℂ)) ∧ ((e (.inl 0) ∈ A ↔ e (.inl 1) ∈ A) → z = 0) := by
  let γ := typeACompactPlaneRotation e
  let Z := rootCompactGenerator (I := Iₛ) γ (typeACompactPlaneRotation_zero e)
  change Complex.I • finiteOrbitDerivative hV ρ v Z = z • v at hz
  have hvZ : finiteOrbitDerivative hV ρ v Z = (-Complex.I * z) • v := by
    calc
      _ = (-Complex.I) • (Complex.I • finiteOrbitDerivative hV ρ v Z) := by simp [smul_smul]
      _ = (-Complex.I) • (z • v) := congrArg (fun w : V ↦ (-Complex.I) • w) hz
      _ = _ := by rw [smul_smul]
  have hγ (t : ℝ) : ρ (γ t) v = Complex.exp (-Complex.I * z * (t : ℂ)) • v :=
    oneParameter_apply_of_eigenvector hV ρ hρ γ (contMDiff_typeACompactPlaneRotation_cayley e)
      (typeACompactPlaneRotation_zero e) (typeACompactPlaneRotation_add e) v _ hvZ t
  have hχ (t : ℝ) (ht : ιₛ (γ t) ∈ typeAOrthogonalBlockSubgroup A) :
      Complex.exp (-Complex.I * z * (t : ℂ)) = 1 := by
    have he := hl (γ t) ht v
    rw [hγ, map_smul, smul_eq_mul] at he
    exact mul_right_cancel₀ hv (he.trans (one_mul _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hχ Real.pi (typeACompactPlaneHalfTurn_mem_block A e))
  have heven : z = 2 * ((-n : ℤ) : ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    calc
      (-Complex.I * (Real.pi : ℂ)) * z = -Complex.I * z * (Real.pi : ℂ) := by ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = (-Complex.I * (Real.pi : ℂ)) * (2 * ((-n : ℤ) : ℂ)) := by push_cast; ring
  refine ⟨⟨-n, heven⟩, fun he ↦ ?_⟩
  by_contra hz₀
  have hn₀ : ((-n : ℤ) : ℂ) ≠ 0 := fun h ↦ hz₀ (by rw [heven, h, mul_zero])
  have hnc : (n : ℂ) ≠ 0 := by simpa only [Int.cast_neg, neg_ne_zero] using hn₀
  let t := Real.pi / (2 * ((-n : ℤ) : ℝ))
  have ht := hχ t (typeACompactPlaneRotation_mem_block_of_same_block A e he t)
  have hphase : -Complex.I * z * (t : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
    rw [heven]
    dsimp only [t]
    push_cast
    field_simp [hnc]
  rw [hphase, Complex.exp_neg, Complex.exp_pi_mul_I] at ht
  norm_num at ht

end Langlands.RealCoveringGroups
