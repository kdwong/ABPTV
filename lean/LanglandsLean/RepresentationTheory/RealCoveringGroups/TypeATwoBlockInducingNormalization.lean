import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockParabolicModular
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLeviSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalCasimirAction

/-! # Scalar inducing actions in the two-block decomposition -/

noncomputable section

open Matrix Representation
open scoped BigOperators Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

attribute [local instance] locallyCompactSpace_typeAParabolic

local notation "B₀[" X "]" => typeAUpperTriangularSubgroup (X)

private def scalarInducingExponent {J : Type*} [Fintype J] [LinearOrder J]
    (lam H : J → ℝ) : ℝ :=
  (∑ i, lam i * H i) + (∑ α ∈ typeAMatrixPositiveRoots J, α) H / 2

private theorem normalizedInducingRepresentation_typeA_scalar_apply
    {J M : Type*} [Fintype J] [LinearOrder J] [Group M] (m : B₀[J] →* M)
    (lam : J → ℝ) (b : B₀[J]) (v : ℂ) :
    normalizedInducingRepresentation m typeAUpperTriangularLog (Representation.trivial ℂ M ℂ)
      (typeAMatrixPositiveRoots J) (typeAMatrixParameter lam) b v =
      Complex.exp (scalarInducingExponent lam (typeAUpperTriangularLog b).toAdd : ℂ) * v := by
  let H := (typeAUpperTriangularLog b).toAdd
  let ρ : (J → ℝ) →ₗ[ℝ] ℝ := ∑ α ∈ typeAMatrixPositiveRoots J, α
  change Complex.exp ((typeAMatrixParameter lam +
    (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp ρ) H) * v = _
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  have h₁ : typeAMatrixParameter lam H = ((∑ i, lam i * H i : ℝ) : ℂ) := by
    change Complex.ofReal ((∑ i, lam i • LinearMap.proj i) H) = _
    simp [LinearMap.sum_apply, smul_eq_mul]
  have h₂ : (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ) (ρ H) = ((ρ H / 2 : ℝ) : ℂ) := by
    change (1 / 2 : ℝ) • Complex.ofReal (ρ H) = _
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    ring
  rw [h₁, h₂, ← Complex.ofReal_add] <;> rfl

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]

/-- The original ambient normalized scalar action is the product of the
two normalized Levi actions times the original parabolic half-modular character.

Blueprint: unitary_shimura.type_a_two_block_inducing_normalization
-/
theorem normalizedInducingRepresentation_typeA_twoBlocks
    (e : J ≃ A ⊕ D) (hA : StrictMono (fun a : A ↦ e.symm (.inl a)))
    (hD : StrictMono (fun d : D ↦ e.symm (.inr d)))
    (hsep : ∀ a d, e.symm (.inl a) < e.symm (.inr d))
    {M MA MD : Type*} [Group M] [Group MA] [Group MD]
    (m : B₀[J] →* M) (mA : B₀[A] →* MA) (mD : B₀[D] →* MD)
    (lam : J → ℝ) (b : B₀[J]) (bA : B₀[A]) (bD : B₀[D]) :
    let w := typeATwoBlockWeights e
    let p := Subgroup.inclusion (typeAUpperTriangular_le_parabolic
      (antitone_typeATwoBlockWeights e hsep)) b
    let lamA : A → ℝ := fun a ↦ lam (e.symm (.inl a))
    let lamD : D → ℝ := fun d ↦ lam (e.symm (.inr d))
    typeATwoBlockLeviMulEquiv e (bA.val,bD.val) = typeAParabolicLeviRetraction w p →
    normalizedInducingRepresentation m typeAUpperTriangularLog (Representation.trivial ℂ M ℂ)
      (typeAMatrixPositiveRoots J) (typeAMatrixParameter lam) b =
    (halfModularCharacter p : ℂˣ).val •
      (normalizedInducingRepresentation mA typeAUpperTriangularLog (Representation.trivial ℂ MA ℂ)
        (typeAMatrixPositiveRoots A) (typeAMatrixParameter lamA) bA *
      normalizedInducingRepresentation mD typeAUpperTriangularLog (Representation.trivial ℂ MD ℂ)
        (typeAMatrixPositiveRoots D) (typeAMatrixParameter lamD) bD) := by
  intro w p lamA lamD hb
  let H := (typeAUpperTriangularLog b).toAdd
  let HA := (typeAUpperTriangularLog bA).toAdd
  let HD := (typeAUpperTriangularLog bD).toAdd
  let c : ℝ := ((Fintype.card D : ℝ) * Real.log bA.val.val.det -
    (Fintype.card A : ℝ) * Real.log bD.val.val.det) / 2
  have hblock := typeATwoBlockLeviMulEquiv_submatrix e (bA.val,bD.val)
  rw [hb] at hblock
  have hdiag (i : J) : (typeAParabolicLeviRetraction w p).val.val i i = b.val.val i i := by
    rw [typeAParabolicLeviRetraction_apply, if_pos rfl] <;> rfl
  have hlogA : (fun a : A ↦ H (e.symm (.inl a))) = HA := by
    funext a
    have h := congrArg (fun X : Matrix (A ⊕ D) (A ⊕ D) ℝ ↦ X (.inl a) (.inl a)) hblock
    change (typeAParabolicLeviRetraction w p).val.val (e.symm (.inl a)) (e.symm (.inl a)) =
      bA.val.val a a at h
    rw [hdiag] at h
    exact congrArg Real.log h
  have hlogD : (fun d : D ↦ H (e.symm (.inr d))) = HD := by
    funext d
    have h := congrArg (fun X : Matrix (A ⊕ D) (A ⊕ D) ℝ ↦ X (.inr d) (.inr d)) hblock
    change (typeAParabolicLeviRetraction w p).val.val (e.symm (.inr d)) (e.symm (.inr d)) =
      bD.val.val d d at h
    rw [hdiag] at h
    exact congrArg Real.log h
  have hparam : (∑ j : J, lam j * H j) = (∑ a : A, lamA a * HA a) +
      (∑ d : D, lamD d * HD d) := by
    rw [← Equiv.sum_comp e.symm (fun j ↦ lam j * H j), Fintype.sum_sum_type]
    change (∑ a : A, lamA a * (fun a : A ↦ H (e.symm (.inl a))) a) +
      (∑ d : D, lamD d * (fun d : D ↦ H (e.symm (.inr d))) d) = _
    rw [hlogA, hlogD]
  have hroot := typeAMatrixPositiveRoots_sum_twoBlocks e hA hD hsep H
  dsimp only at hroot
  rw [hlogA, hlogD, typeAUpperTriangularLog_sum bA, typeAUpperTriangularLog_sum bD] at hroot
  have hexp : scalarInducingExponent lam H = c +
      scalarInducingExponent lamA HA + scalarInducingExponent lamD HD := by
    unfold scalarInducingExponent c
    rw [hparam, hroot]
    ring
  have hhalf := halfModularCharacter_typeATwoBlockParabolic e p
  have hq : (typeATwoBlockLeviMulEquiv e).symm (typeAParabolicLeviRetraction w p) =
      (bA.val,bD.val) := by
    rw [← hb, MulEquiv.symm_apply_apply]
  dsimp only at hhalf
  rw [hq] at hhalf
  change (halfModularCharacter p : ℂˣ).val = (Real.exp c : ℂ) at hhalf
  apply LinearMap.ext
  intro v
  change normalizedInducingRepresentation m typeAUpperTriangularLog (Representation.trivial ℂ M ℂ)
      (typeAMatrixPositiveRoots J) (typeAMatrixParameter lam) b v =
    (halfModularCharacter p : ℂˣ).val *
      normalizedInducingRepresentation mA typeAUpperTriangularLog (Representation.trivial ℂ MA ℂ)
        (typeAMatrixPositiveRoots A) (typeAMatrixParameter lamA) bA
        (normalizedInducingRepresentation mD typeAUpperTriangularLog (Representation.trivial ℂ MD ℂ)
          (typeAMatrixPositiveRoots D) (typeAMatrixParameter lamD) bD v)
  simp only [normalizedInducingRepresentation_typeA_scalar_apply, hhalf]
  change Complex.exp (scalarInducingExponent lam H : ℂ) * v =
    (Real.exp c : ℂ) * (Complex.exp (scalarInducingExponent lamA HA : ℂ) *
      (Complex.exp (scalarInducingExponent lamD HD : ℂ) * v))
  rw [hexp, Complex.ofReal_exp]
  simp only [Complex.ofReal_add, Complex.exp_add, mul_assoc]

end Langlands.RealCoveringGroups
