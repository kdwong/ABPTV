import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedRootDatum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootPairingMetaplecticParity

/-!
# Equality of associated Weyl operators

The home entry is `unitary_shimura.weyl_operator_comparison` (ABPTV, Lemma 13.7).
The covering and associated linear expressions use the same representation of
the original Weyl group and the same reflection elements. Their coroot spaces
are those of `P` and either `P` or `P.flip`, as prescribed in Definition 6.1.
The coroot scaling and reflection identities discharge all hypotheses of the
general ordered-product comparison. Taking the scalar field to be the fraction
field of complex polynomials gives the rational identity; taking it to be `ℂ`
gives the equality of ordinary operators on the common regular domain.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {ι X Y F E : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [Field F] [Algebra ℚ F]
  [AddCommGroup E] [Module F E]

/-- Multiplication by two commutes with the coreflections of any root pairing. -/
theorem associatedScaling_coreflection (P : RootPairing ι ℚ X Y) (i : ι) (y : Y) :
    associatedScaling (P.coreflection i y) =
      P.coreflection i (associatedScaling y) := by
  simp

/-- Lemma 13.7 for the retained root system, for every word and every
representation of the common Weyl group.

Blueprint: unitary_shimura.weyl_operator_comparison
-/
theorem associated_weylWordOperator_eq (P : RootPairing ι ℚ X Y)
    (σ : Representation F P.weylGroup E) (word : List ι) (ν : Y →ₗ[ℚ] F) :
    weylWordOperator P σ (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 2) word ν =
      weylWordOperator P σ (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 1) word
        (ν.comp (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap) := by
  apply weylWordOperator_comp
  · intro i
    rfl
  · exact associatedScaling_coreflection P

/-- The ordinary domains agree in the retained-root-system case. -/
theorem associated_weylWordRegular_iff (P : RootPairing ι ℚ X Y)
    (word : List ι) (ν : Y →ₗ[ℚ] F) :
    WeylWordRegular P (fun _ ↦ 2) word ν ↔
      WeylWordRegular P (fun _ ↦ 1) word
        (ν.comp (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap) := by
  apply weylWordRegular_comp_iff
  · intro i
    rfl
  · exact associatedScaling_coreflection P

section Dual

variable (P : RootPairing ι ℚ X Y) [Fintype ι] [P.IsRootSystem]

/-- Lemma 13.7 for the dual root system, with the prescribed associated
Cartan map and its computed coroot multipliers.

Blueprint: unitary_shimura.weyl_operator_comparison
-/
theorem associatedDual_weylWordOperator_eq (long : ι)
    (σ : Representation F P.weylGroup E) (word : List ι) (ν : Y →ₗ[ℚ] F) :
    weylWordOperator P σ (RootPairing.weylGroup.ofIdx P)
        (fun i ↦ 2 * relativeRootLength P long i) word ν =
      weylWordOperator P.flip σ (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 1) word
        (ν.comp (associatedDualScaling P long).toLinearMap) := by
  apply weylWordOperator_comp
  · exact associatedDualScaling_root P long
  · exact associatedDualScaling_reflection P long

/-- The ordinary domains agree in the dual-root-system case. -/
theorem associatedDual_weylWordRegular_iff (long : ι)
    (word : List ι) (ν : Y →ₗ[ℚ] F) :
    WeylWordRegular P (fun i ↦ 2 * relativeRootLength P long i) word ν ↔
      WeylWordRegular P.flip (fun _ ↦ 1) word
        (ν.comp (associatedDualScaling P long).toLinearMap) := by
  apply weylWordRegular_comp_iff
  · exact associatedDualScaling_root P long
  · exact associatedDualScaling_reflection P long

open scoped Classical in
/-- The dual comparison with multiplier two on long roots and one on short
roots, which are precisely the metaplectic multipliers in this case.

Blueprint: unitary_shimura.weyl_operator_comparison
-/
theorem associatedDual_weylWordOperator_eq_metaplectic [P.IsNotG2] (long : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (σ : Representation F P.weylGroup E) (word : List ι) (ν : Y →ₗ[ℚ] F) :
    weylWordOperator P σ (RootPairing.weylGroup.ofIdx P)
        (fun i ↦ if ∀ j, P.RootForm (P.root j) (P.root j) ≤
          P.RootForm (P.root i) (P.root i) then 2 else 1) word ν =
      weylWordOperator P.flip σ (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 1) word
        (ν.comp (associatedDualScaling P long).toLinearMap) := by
  simpa only [associatedDualScaling_multiplier_of_maximal P long _ hmax] using
    associatedDual_weylWordOperator_eq P long σ word ν

end Dual

section ComplexParameters

open scoped TensorProduct

/-- Restriction of a complexified Cartan parameter to the rational coroot
space carries the transpose of the scalar extension to ordinary precomposition. -/
theorem parameter_comp_baseChange {V : Type*} [AddCommGroup V] [Module ℚ V]
    (D : V ≃ₗ[ℚ] Y) (ν : Module.Dual ℂ (ℂ ⊗[ℚ] Y)) :
    ((ν.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ Y 1)).comp D.toLinearMap =
      (((LinearEquiv.baseChange ℚ ℂ V Y D).dualMap ν).restrictScalars ℚ).comp
        (TensorProduct.mk ℚ ℂ V 1) := by
  ext y
  change ν (1 ⊗ₜ[ℚ] D y) = ν (LinearEquiv.baseChange ℚ ℂ V Y D (1 ⊗ₜ[ℚ] y))
  rw [LinearEquiv.baseChange_tmul]

/-- The retained-system identity at the actual complexified Cartan parameter
and its transpose under the prescribed associated Cartan map.

Blueprint: unitary_shimura.weyl_operator_comparison
-/
theorem associated_complex_weylWordOperator_eq (P : RootPairing ι ℚ X Y)
    [Module ℂ E] (σ : Representation ℂ P.weylGroup E) (word : List ι)
    (ν : Module.Dual ℂ (ℂ ⊗[ℚ] Y)) :
    weylWordOperator P σ (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 2) word
        ((ν.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ Y 1)) =
      weylWordOperator P σ (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 1) word
        ((LinearMap.restrictScalars ℚ
          ((LinearEquiv.baseChange ℚ ℂ Y Y associatedScaling).dualMap ν)).comp
            (TensorProduct.mk ℚ ℂ Y 1)) := by
  simpa only [parameter_comp_baseChange] using
    associated_weylWordOperator_eq P σ word
      ((ν.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ Y 1))

/-- The dual-system identity at the actual complexified Cartan parameter
and its transpose under the prescribed associated Cartan map.

Blueprint: unitary_shimura.weyl_operator_comparison
-/
theorem associatedDual_complex_weylWordOperator_eq (P : RootPairing ι ℚ X Y)
    [Fintype ι] [P.IsRootSystem] (long : ι) [Module ℂ E]
    (σ : Representation ℂ P.weylGroup E) (word : List ι)
    (ν : Module.Dual ℂ (ℂ ⊗[ℚ] Y)) :
    weylWordOperator P σ (RootPairing.weylGroup.ofIdx P)
        (fun i ↦ 2 * relativeRootLength P long i) word
        ((ν.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ Y 1)) =
      weylWordOperator P.flip σ (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 1) word
        ((LinearMap.restrictScalars ℚ
          ((LinearEquiv.baseChange ℚ ℂ X Y (associatedDualScaling P long)).dualMap ν)).comp
            (TensorProduct.mk ℚ ℂ X 1)) := by
  simpa only [parameter_comp_baseChange] using
    associatedDual_weylWordOperator_eq P long σ word
      ((ν.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ Y 1))

end ComplexParameters

section RationalIdentity

variable {κ : Type*} [Module ℂ E]

open scoped TensorProduct

/-- The retained-system comparison as an identity of rational operators in
the coordinates of the Cartan parameter.

Blueprint: unitary_shimura.weyl_operator_comparison
-/
theorem associated_rational_weylWordOperator_eq (P : RootPairing ι ℚ X Y)
    (b : Module.Basis κ ℚ Y)
    (σ : Representation ℂ P.weylGroup E)
    (word : List ι) :
    let σF := (Module.End.baseChangeHom ℂ
      (FractionRing (MvPolynomial κ ℂ)) E).toMonoidHom.comp σ
    weylWordOperator P σF (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 2) word
        (genericCartanParameter b) =
      weylWordOperator P σF (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 1) word
        ((genericCartanParameter b).comp (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap) :=
  associated_weylWordOperator_eq P _ word (genericCartanParameter b)

/-- The dual-system comparison as an identity of rational operators in
the coordinates of the Cartan parameter.

Blueprint: unitary_shimura.weyl_operator_comparison
-/
theorem associatedDual_rational_weylWordOperator_eq (P : RootPairing ι ℚ X Y)
    [Fintype ι] [P.IsRootSystem] (long : ι) (b : Module.Basis κ ℚ Y)
    (σ : Representation ℂ P.weylGroup E)
    (word : List ι) :
    let σF := (Module.End.baseChangeHom ℂ
      (FractionRing (MvPolynomial κ ℂ)) E).toMonoidHom.comp σ
    weylWordOperator P σF (RootPairing.weylGroup.ofIdx P)
        (fun i ↦ 2 * relativeRootLength P long i) word (genericCartanParameter b) =
      weylWordOperator P.flip σF (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 1) word
        ((genericCartanParameter b).comp (associatedDualScaling P long).toLinearMap) :=
  associatedDual_weylWordOperator_eq P long _ word (genericCartanParameter b)

end RationalIdentity

end Langlands.RealCoveringGroups
