import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Complex.Basic

/-!
# Rational Weyl operators

The home entry is `unitary_shimura.rank_one_weyl_operator`.
For a rational coroot space `Y`, parameters are rational-linear maps `Y →ₗ[ℚ] F`.
When `F = ℂ`, restriction to `1 ⊗ Y` identifies these with the complex dual of
`ℂ ⊗[ℚ] Y`. Reflections act on parameters by precomposition with coreflections.

A word `[α₁, ..., αᵣ]` means that `α₁` acts first. Its operator is the product
`Rᵣ * ... * R₁`, and multiplication of endomorphisms is composition. Thus the
parameter at the next factor is the reflection of the current parameter.
The formulas represent ordinary operators only on `WeylWordRegular`.
Field inversion at zero does not specify a value of a singular operator.

The same formulas over the fraction field of complex polynomials, at the
parameter sending a basis vector to its corresponding variable, are rational
operator-valued functions. No reduced-expression independence is asserted.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {F E W ι X Y U V : Type*} [Field F] [Algebra ℚ F]
  [AddCommGroup E] [Module F E] [Monoid W]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

/-- The normalized factor is `(1 + z)⁻¹ • (I + z • S)`.
Its ordinary domain is `1 + z ≠ 0`.

Blueprint: unitary_shimura.rank_one_weyl_operator
-/
def normalizedWeylFactor (S : Module.End F E) (z : F) : Module.End F E :=
  (1 + z)⁻¹ • (1 + z • S)

/-- For a word whose first letter acts first, take the ordered product of
normalized factors, transforming the parameter by each preceding reflection.

Blueprint: unitary_shimura.rank_one_weyl_operator
-/
def weylWordOperator (P : RootPairing ι ℚ X Y) (σ : Representation F W E)
    (s : ι → W) (τ : ι → ℚ) : List ι → (Y →ₗ[ℚ] F) → Module.End F E
  | [], _ => 1
  | i :: word, ν =>
    weylWordOperator P σ s τ word (ν.comp (P.coreflection i).toLinearMap) *
      normalizedWeylFactor (σ (s i)) (algebraMap ℚ F (τ i) * ν (P.coroot i))

/-- A parameter is regular for a word if every factor in the prescribed
ordered product has nonzero denominator, with the preceding reflections
applied to the parameter at each stage.

Blueprint: unitary_shimura.rank_one_weyl_operator
-/
def WeylWordRegular (P : RootPairing ι ℚ X Y) (τ : ι → ℚ) :
    List ι → (Y →ₗ[ℚ] F) → Prop
  | [], _ => True
  | i :: word, ν =>
    1 + algebraMap ℚ F (τ i) * ν (P.coroot i) ≠ 0 ∧
      WeylWordRegular P τ word (ν.comp (P.coreflection i).toLinearMap)

omit [Algebra ℚ F] in
@[simp] theorem normalizedWeylFactor_zero (S : Module.End F E) :
    normalizedWeylFactor S 0 = 1 := by
  simp [normalizedWeylFactor]

omit [Algebra ℚ F] in
theorem normalizedWeylFactor_apply_eigenvector (S : Module.End F E) (z ε : F)
    (v : E) (hv : S v = ε • v) :
    normalizedWeylFactor S z v = ((1 + z * ε) / (1 + z)) • v := by
  change (1 + z)⁻¹ • (v + z • S v) = _
  rw [hv, smul_smul]
  calc
    _ = (1 + z)⁻¹ • ((1 + z * ε) • v) := by rw [add_smul, one_smul]
    _ = _ := by rw [smul_smul, div_eq_mul_inv, mul_comm]

/-- Pullback of a parameter commutes with the corresponding reflections
whenever the specified map of coroot spaces intertwines those reflections. -/
theorem parameter_comp_coreflection (P : RootPairing ι ℚ X Y)
    (Q : RootPairing ι ℚ U V) (D : V →ₗ[ℚ] Y)
    (hD : ∀ i y, D (Q.coreflection i y) = P.coreflection i (D y))
    (ν : Y →ₗ[ℚ] F) (i : ι) :
    (ν.comp (P.coreflection i).toLinearMap).comp D =
      (ν.comp D).comp (Q.coreflection i).toLinearMap := by
  ext y
  exact congrArg ν (hD i y).symm

/-- Coroot scaling and reflection intertwining give equality of the complete
ordered products, over any field containing the rational numbers.

Blueprint: unitary_shimura.weyl_operator_comparison
-/
theorem weylWordOperator_comp (P : RootPairing ι ℚ X Y)
    (Q : RootPairing ι ℚ U V) (σ : Representation F W E) (s : ι → W)
    (τ : ι → ℚ) (D : V →ₗ[ℚ] Y)
    (hcoroot : ∀ i, D (Q.coroot i) = τ i • P.coroot i)
    (hreflection : ∀ i y, D (Q.coreflection i y) = P.coreflection i (D y))
    (word : List ι) (ν : Y →ₗ[ℚ] F) :
    weylWordOperator P σ s τ word ν =
      weylWordOperator Q σ s (fun _ ↦ 1) word (ν.comp D) := by
  induction word generalizing ν with
  | nil => rfl
  | cons i word ih =>
    have hz : algebraMap ℚ F 1 * (ν.comp D) (Q.coroot i) =
        algebraMap ℚ F (τ i) * ν (P.coroot i) := by
      simp [hcoroot, Algebra.smul_def]
    simp only [weylWordOperator]
    rw [ih, parameter_comp_coreflection P Q D hreflection, hz]

/-- Corresponding words have precisely the same ordinary domain. -/
theorem weylWordRegular_comp_iff (P : RootPairing ι ℚ X Y)
    (Q : RootPairing ι ℚ U V) (τ : ι → ℚ) (D : V →ₗ[ℚ] Y)
    (hcoroot : ∀ i, D (Q.coroot i) = τ i • P.coroot i)
    (hreflection : ∀ i y, D (Q.coreflection i y) = P.coreflection i (D y))
    (word : List ι) (ν : Y →ₗ[ℚ] F) :
    WeylWordRegular P τ word ν ↔
      WeylWordRegular Q (fun _ ↦ 1) word (ν.comp D) := by
  induction word generalizing ν with
  | nil => rfl
  | cons i word ih =>
    have hz : algebraMap ℚ F 1 * (ν.comp D) (Q.coroot i) =
        algebraMap ℚ F (τ i) * ν (P.coroot i) := by
      simp [hcoroot, Algebra.smul_def]
    simp only [WeylWordRegular]
    rw [ih, parameter_comp_coreflection P Q D hreflection, hz]

section UniversalParameter

variable {κ : Type*}

/-- The universal Cartan parameter relative to a basis sends its `i`th basis
vector to the variable `X i` in the fraction field of complex polynomials.

Blueprint: unitary_shimura.rank_one_weyl_operator
-/
def genericCartanParameter (b : Module.Basis κ ℚ Y) :
    Y →ₗ[ℚ] FractionRing (MvPolynomial κ ℂ) :=
  b.constr ℚ fun i ↦ algebraMap _ _ (MvPolynomial.X i : MvPolynomial κ ℂ)

@[simp] theorem genericCartanParameter_basis (b : Module.Basis κ ℚ Y) (i : κ) :
    genericCartanParameter b (b i) =
      algebraMap (MvPolynomial κ ℂ) (FractionRing (MvPolynomial κ ℂ)) (MvPolynomial.X i) := by
  simp [genericCartanParameter]

/-- Polynomial linear parameters with zero constant term have no singular
denominators when regarded as parameters over the rational-function field. -/
theorem weylWordRegular_algebraMap (P : RootPairing ι ℚ X Y) (τ : ι → ℚ)
    (word : List ι) (μ : Y →ₗ[ℚ] MvPolynomial κ ℂ)
    (hμ : ∀ y, MvPolynomial.constantCoeff (μ y) = 0) :
    WeylWordRegular P τ word
      ((LinearMap.restrictScalars ℚ
        (Algebra.linearMap (MvPolynomial κ ℂ) (FractionRing (MvPolynomial κ ℂ)))).comp μ) := by
  let j := LinearMap.restrictScalars ℚ
    (Algebra.linearMap (MvPolynomial κ ℂ) (FractionRing (MvPolynomial κ ℂ)))
  change WeylWordRegular P τ word (j.comp μ)
  induction word generalizing μ with
  | nil => trivial
  | cons i word ih =>
    constructor
    · have hd : 1 + (τ i) • μ (P.coroot i) ≠ 0 := by
        intro hz
        have hc := congrArg (MvPolynomial.constantCoeff : MvPolynomial κ ℂ → ℂ) hz
        simp [hμ] at hc
      intro hz
      apply hd
      apply IsFractionRing.injective (MvPolynomial κ ℂ) (FractionRing (MvPolynomial κ ℂ))
      change j (1 + (τ i) • μ (P.coroot i)) = j 0
      rw [map_add, map_smul, map_zero]
      simpa [j, Algebra.smul_def] using hz
    · exact ih (μ.comp (P.coreflection i).toLinearMap) (fun y ↦ hμ _)

/-- Every word is regular at the universal rational-function parameter. -/
theorem weylWordRegular_generic (P : RootPairing ι ℚ X Y) (τ : ι → ℚ)
    (word : List ι) (b : Module.Basis κ ℚ Y) :
    WeylWordRegular P τ word (genericCartanParameter b) := by
  let μ : Y →ₗ[ℚ] MvPolynomial κ ℂ := b.constr ℚ fun i ↦ MvPolynomial.X i
  have he : genericCartanParameter b =
      ((LinearMap.restrictScalars ℚ
        (Algebra.linearMap (MvPolynomial κ ℂ) (FractionRing (MvPolynomial κ ℂ)))).comp μ) := by
    apply b.ext
    intro i
    simp [genericCartanParameter, μ]
  rw [he]
  apply weylWordRegular_algebraMap
  intro y
  simp [μ, Module.Basis.constr_apply, Finsupp.sum]

end UniversalParameter

end Langlands.RealCoveringGroups
