import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IsotypicEvaluation
import Mathlib.RepresentationTheory.Maschke

/-!
# Evaluation for irreducible normalizer representations

ABPTV Lemma 10.2: the inverse tensor-Hom construction for an irreducible
normalizer representation containing the extending subgroup type.
-/

noncomputable section
namespace Langlands.RealCoveringGroups
open Representation
open scoped MonoidAlgebra TensorProduct

variable {G F V : Type*} [Group G]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
  (H : Subgroup G) [H.Normal] (μ : Representation ℂ G F) (τ : Representation ℂ G V)

omit [H.Normal] in
/-- The ordinary intertwiner realization preserves evaluation.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerMultiplicityEvaluation_hom_tensor
    (x : NormalizerMultiplicity H μ τ ⊗[ℂ] F) :
    multiplicityEvaluation (μ.comp H.subtype) (τ.comp H.subtype)
      (TensorProduct.congr (normalizerMultiplicityEquivHom H μ τ) (LinearEquiv.refl ℂ F) x) =
      normalizerMultiplicityEvaluation H μ τ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An irreducible normalizer representation containing the extending type
restricts isotypically to that type.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerRestriction_isIsotypic_of_contains
    [IsIrreducible τ] [IsIrreducible (μ.comp H.subtype)]
    (f : IntertwiningMap (μ.comp H.subtype) (τ.comp H.subtype))
    (hf : Function.Injective f) :
    IsIsotypicOfType ℂ[H] (Representation.asModule (τ.comp H.subtype)) (Representation.asModule (μ.comp H.subtype)) := by
  let μH : Representation ℂ H F := μ.comp H.subtype
  have : Nontrivial μH.asModule := IsSimpleModule.nontrivial ℂ[H] μH.asModule
  have : Nontrivial F := μH.asModuleEquiv.symm.toEquiv.nontrivial
  apply isotypic_of_multiplicityEvaluation_surjective
  intro v
  obtain ⟨x, hx⟩ := normalizerMultiplicityEvaluation_surjective_of_contains H μ τ f hf v
  refine ⟨TensorProduct.congr (normalizerMultiplicityEquivHom H μ τ)
    (LinearEquiv.refl ℂ F) x, ?_⟩
  exact (normalizerMultiplicityEvaluation_hom_tensor H μ τ x).trans hx

/-- The actual evaluation map is bijective, not merely an abstract dimension comparison.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerMultiplicityEvaluation_bijective
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ V]
    [IsIrreducible τ] [IsIrreducible (μ.comp H.subtype)]
    [IsSemisimpleModule ℂ[H] (Representation.asModule (τ.comp H.subtype))]
    (f : IntertwiningMap (μ.comp H.subtype) (τ.comp H.subtype))
    (hf : Function.Injective f) :
    Function.Bijective (normalizerMultiplicityEvaluation H μ τ) := by
  let μH : Representation ℂ H F := μ.comp H.subtype
  have : Nontrivial μH.asModule := IsSimpleModule.nontrivial ℂ[H] μH.asModule
  have : Nontrivial F := μH.asModuleEquiv.symm.toEquiv.nontrivial
  have hd : Module.finrank ℂ (NormalizerMultiplicity H μ τ ⊗[ℂ] F) =
      Module.finrank ℂ V := by
    rw [(TensorProduct.congr (normalizerMultiplicityEquivHom H μ τ)
      (LinearEquiv.refl ℂ F)).finrank_eq]
    exact finrank_multiplicity_tensor_of_isotypic _ _
      (normalizerRestriction_isIsotypic_of_contains H μ τ f hf)
  have hs := normalizerMultiplicityEvaluation_surjective_of_contains H μ τ f hf
  have hi : Function.Injective (normalizerMultiplicityEvaluation H μ τ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℂ) (V := NormalizerMultiplicity H μ τ ⊗[ℂ] F) (V₂ := V)
      hd (f := normalizerMultiplicityEvaluation H μ τ)).mpr hs
  exact ⟨hi, hs⟩

/-- Evaluation gives the normalizer representation isomorphism stated in Lemma 10.2.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerMultiplicityEvaluationEquiv
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ V]
    [IsIrreducible τ] [IsIrreducible (μ.comp H.subtype)]
    [IsSemisimpleModule ℂ[H] (Representation.asModule (τ.comp H.subtype))]
    (f : IntertwiningMap (μ.comp H.subtype) (τ.comp H.subtype))
    (hf : Function.Injective f) :
    Representation.Equiv
      (normalizerTensorRepresentation H μ (normalizerMultiplicityRepresentation H μ τ)) τ :=
  (normalizerMultiplicityEvaluationIntertwiner H μ τ).ofBijective
    (normalizerMultiplicityEvaluation_bijective H μ τ f hf)

/-- In the paper the subgroup is finite, so Maschke supplies the semisimplicity
needed above; it is not an additional hypothesis of the original application.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerMultiplicityEvaluationEquiv_of_finite [Finite H]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ V]
    [IsIrreducible τ] [IsIrreducible (μ.comp H.subtype)]
    (f : IntertwiningMap (μ.comp H.subtype) (τ.comp H.subtype))
    (hf : Function.Injective f) :
    Representation.Equiv
      (normalizerTensorRepresentation H μ (normalizerMultiplicityRepresentation H μ τ)) τ :=
  normalizerMultiplicityEvaluationEquiv H μ τ f hf
end Langlands.RealCoveringGroups