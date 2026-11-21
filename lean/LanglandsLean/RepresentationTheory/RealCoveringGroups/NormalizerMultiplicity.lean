import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible

/-!
# Normalizer multiplicity representations

The covariant Hom space used in ABPTV Lemma 10.2, printed p.728, is
realized as the invariant subspace of Mathlib's conjugation representation.
This file constructs its quotient action and the evaluation intertwiner.
It does not yet prove the irreducible correspondence of Lemma 10.2.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Representation
open scoped TensorProduct

variable {k G F V : Type*} [Field k] [Group G]
  [AddCommGroup F] [Module k F] [AddCommGroup V] [Module k V]
  (H : Subgroup G) [H.Normal] (μ : Representation k G F) (τ : Representation k G V)

/-- The covariant multiplicity space `Hom_H(F,V)` in Lemma 10.2.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
abbrev NormalizerMultiplicity := Representation.invariants ((linHom μ τ).comp H.subtype)

/-- Identification with the ordinary space of intertwining maps.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerMultiplicityEquivHom : NormalizerMultiplicity H μ τ ≃ₗ[k]
    IntertwiningMap (μ.comp H.subtype) (τ.comp H.subtype) :=
  invariantsEquivIntertwiningMap (μ.comp H.subtype) (τ.comp H.subtype)

/-- The quotient action on the multiplicity space, by conjugation.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
abbrev normalizerMultiplicityRepresentation :
    Representation k (G ⧸ H) (NormalizerMultiplicity H μ τ) :=
  (linHom μ τ).quotientToInvariants H

/-- The quotient action is precisely the formula in Lemma 10.2.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerMultiplicityRepresentation_apply (g : G)
    (f : NormalizerMultiplicity H μ τ) (v : F) :
    ((normalizerMultiplicityRepresentation H μ τ (g : G ⧸ H) f).val) v =
      τ g (f.val (μ g⁻¹ v)) := rfl

/-- Tensoring a quotient representation with the extending type, as in Lemma 10.2.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
abbrev normalizerTensorRepresentation {E : Type*} [AddCommGroup E] [Module k E]
    (σ : Representation k (G ⧸ H) E) : Representation k G (E ⊗[k] F) :=
  Representation.tprod (σ.comp (QuotientGroup.mk' H)) μ

/-- Evaluation on the covariant multiplicity space.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerMultiplicityEvaluation :
    (NormalizerMultiplicity H μ τ ⊗[k] F) →ₗ[k] V :=
  TensorProduct.lift
    { toFun := fun f => f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [H.Normal] in
@[simp]
theorem normalizerMultiplicityEvaluation_tmul
    (f : NormalizerMultiplicity H μ τ) (v : F) :
    normalizerMultiplicityEvaluation H μ τ (f ⊗ₜ[k] v) = f.val v := rfl

/-- Evaluation is equivariant for the normalizer action.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerMultiplicityEvaluationIntertwiner : IntertwiningMap
    (normalizerTensorRepresentation H μ (normalizerMultiplicityRepresentation H μ τ)) τ where
  toLinearMap := normalizerMultiplicityEvaluation H μ τ
  isIntertwining' g := by
    ext f v
    change τ g (f.val (μ g⁻¹ (μ g v))) = τ g (f.val v)
    simp
/-- For an irreducible target containing the fixed type, evaluation is surjective.
This proves the surjectivity part of Lemma 10.2, not its bijectivity.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerMultiplicityEvaluation_surjective [IsIrreducible τ]
    (h : ∃ f : NormalizerMultiplicity H μ τ, ∃ v : F, f.val v ≠ 0) :
    Function.Surjective (normalizerMultiplicityEvaluation H μ τ) := by
  change Function.Surjective (normalizerMultiplicityEvaluationIntertwiner H μ τ)
  have hs : Function.Surjective (normalizerMultiplicityEvaluationIntertwiner H μ τ) ∨
      normalizerMultiplicityEvaluationIntertwiner H μ τ = 0 :=
    IsIrreducible.surjective_or_eq_zero (ρ := τ)
      (σ := normalizerTensorRepresentation H μ (normalizerMultiplicityRepresentation H μ τ))
      (normalizerMultiplicityEvaluationIntertwiner H μ τ)
  apply hs.resolve_right
  intro hz
  obtain ⟨f, v, hfv⟩ := h
  apply hfv
  have hh := congrArg (fun e => e (f ⊗ₜ[k] v)) hz
  exact hh
/-- Containment of the fixed type implies surjectivity of the evaluation map.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerMultiplicityEvaluation_surjective_of_contains
    [IsIrreducible τ] [Nontrivial F]
    (f : IntertwiningMap (μ.comp H.subtype) (τ.comp H.subtype))
    (hf : Function.Injective f) :
    Function.Surjective (normalizerMultiplicityEvaluation H μ τ) := by
  apply normalizerMultiplicityEvaluation_surjective H μ τ
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  refine ⟨(normalizerMultiplicityEquivHom H μ τ).symm f, v, ?_⟩
  change f v ≠ 0
  intro h
  exact hv (hf (h.trans (map_zero f).symm))
end Langlands.RealCoveringGroups