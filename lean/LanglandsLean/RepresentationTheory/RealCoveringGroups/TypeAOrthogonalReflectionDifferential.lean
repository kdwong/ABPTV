import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADeterminantKernelAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockExponential

/-! # Coordinate reflection on the compact differential and Grassmannian functions -/

noncomputable section

open Matrix Module
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "𝔨" => GroupLieAlgebra Iₛ SO
local notation "ιₛ" => ((GeneralLinearGroup.det.comp (K).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := J)))

local instance : LieGroup Iₛ (minSmoothness ℝ 3) SO :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Coordinate reflection intertwines the complexified special orthogonal
differential through the literal matrix complexification.

Blueprint: unitary_shimura.type_a_orthogonal_reflection_complex_differential
-/
theorem typeAOrthogonalReflection_complexDifferential
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ) hV (ρ.comp ιₛ))
    (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so J ℂ)
    (hφ : ∀ (z : ℂ) (X : 𝔨) (a b : J), (φ (z ⊗ₜ[ℝ] X) : Matrix J J ℂ) a b =
      z * (((2 : ℝ) • ((show ↥S from X) : M)) a b : ℝ))
    (j : J) (X Y : ℂ ⊗[ℝ] 𝔨)
    (hY : let R := Matrix.diagonal (fun i : J ↦ if i = j then (-1 : ℂ) else 1)
      (φ Y : Matrix J J ℂ) = R * (φ X : Matrix J J ℂ) * R) (v : V) :
    let g := typeAOrthogonalReflection j
    complexifiedFiniteRepresentationDifferential hV (ρ.comp ιₛ) hρ Y (ρ g v) =
      ρ g (complexifiedFiniteRepresentationDifferential hV (ρ.comp ιₛ) hρ X v) := by
  let g := typeAOrthogonalReflection j
  let ε (i : J) : ℝ := if i = j then -1 else 1
  let A (Z : 𝔨) : M := (show ↥S from Z)
  let U (Z : ℂ ⊗[ℝ] 𝔨) := complexificationPart Complex.reLm Z
  let W (Z : ℂ ⊗[ℝ] 𝔨) := complexificationPart Complex.imLm Z
  have hz (Z : ℂ ⊗[ℝ] 𝔨) :
      Z = (1 : ℂ) ⊗ₜ[ℝ] U Z + Complex.I ⊗ₜ[ℝ] W Z := complexification_eq_parts Z
  have hentry (Z : ℂ ⊗[ℝ] 𝔨) (a b : J) :
      (φ Z : Matrix J J ℂ) a b =
        ((2 * A (U Z) a b : ℝ) : ℂ) + Complex.I * ((2 * A (W Z) a b : ℝ) : ℂ) := by
    conv_lhs => rw [hz Z, map_add]
    change (φ ((1 : ℂ) ⊗ₜ[ℝ] U Z) : Matrix J J ℂ) a b +
      (φ (Complex.I ⊗ₜ[ℝ] W Z) : Matrix J J ℂ) a b = _
    simp only [hφ, Matrix.smul_apply, smul_eq_mul, one_mul, A]
  have hε (a : J) : (if a = j then (-1 : ℂ) else 1) = (ε a : ℂ) := by
    by_cases ha : a = j <;> simp [ε, ha]
  have hconj (a b : J) : (φ Y : Matrix J J ℂ) a b =
      (ε a : ℂ) * (φ X : Matrix J J ℂ) a b * (ε b : ℂ) := by
    have h := congrArg (fun B : Matrix J J ℂ ↦ B a b) hY
    simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul, hε] using h
  have hU : A (U Y) = (g.val : M) * A (U X) * ((g⁻¹).val : M) := by
    change A (U Y) = Matrix.diagonal ε * A (U X) * Matrix.diagonal ε
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h := congrArg Complex.re (hconj a b)
    simp only [hentry, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at h
    linear_combination h / 2
  have hW : A (W Y) = (g.val : M) * A (W X) * ((g⁻¹).val : M) := by
    change A (W Y) = Matrix.diagonal ε * A (W X) * Matrix.diagonal ε
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h := congrArg Complex.im (hconj a b)
    simp only [hentry, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add, one_mul] at h
    linear_combination h / 2
  change complexifiedFiniteRepresentationDifferential hV (ρ.comp ιₛ) hρ Y (ρ g v) =
    ρ g (complexifiedFiniteRepresentationDifferential hV (ρ.comp ιₛ) hρ X v)
  rw [hz Y, hz X, map_add, map_add, complexifiedFiniteRepresentationDifferential_tmul,
    complexifiedFiniteRepresentationDifferential_tmul, complexifiedFiniteRepresentationDifferential_tmul,
    complexifiedFiniteRepresentationDifferential_tmul, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    map_add, map_smul, map_smul,
    typeAOrthogonal_differential_intertwines_conjugation hV ρ hρ g (U X) (U Y) hU v,
    typeAOrthogonal_differential_intertwines_conjugation hV ρ hρ g (W X) (W Y) hW v]

/-- Identity evaluation of an orthogonal Grassmannian coefficient is
invariant under any coordinate reflection.

Blueprint: unitary_shimura.type_a_grassmann_reflection_evaluation
-/
theorem typeAOrthogonalGrassmann_evaluation_reflection
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Finset J) (j : J) (ρ : Representation ℂ K V) :
    let B := typeAOrthogonalBlockSubgroup A
    let σ := Representation.coind B.subtype (Representation.trivial ℂ B ℂ)
    ∀ (f : ρ.IntertwiningMap σ) (v : V),
      (f (ρ (typeAOrthogonalReflection j) v)).val 1 = (f v).val 1 := by
  intro B σ f v
  let g := typeAOrthogonalReflection j
  have hg : g ∈ B := by
    apply (mem_typeAOrthogonalBlockSubgroup_iff A g).mpr
    intro a b hab
    have hne : a ≠ b := fun h ↦ hab (h ▸ Iff.rfl)
    change Matrix.diagonal (fun i : J ↦ if i = j then (-1 : ℝ) else 1) a b = 0
    exact Matrix.diagonal_apply_ne _ hne
  have h := congrArg (fun w : Representation.coindV B.subtype (Representation.trivial ℂ B ℂ) ↦
    w.val (1 : K)) (f.isIntertwining ρ σ g v)
  change (f (ρ g v)).val 1 = (f v).val (1 * g) at h
  change (f (ρ g v)).val 1 = _
  rw [h, one_mul]
  have hb := (f v).property (⟨g, hg⟩ : B) 1
  change (f v).val (g * 1) = (f v).val 1 at hb
  simpa only [mul_one] using hb

end Langlands.RealCoveringGroups
