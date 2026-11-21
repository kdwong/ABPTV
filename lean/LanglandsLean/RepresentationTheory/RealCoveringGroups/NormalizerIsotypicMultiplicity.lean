import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence

/-! # Evaluation onto a normalizer-stable isotypic subspace

Home entry: `unitary_shimura.compact_multiplicity_weyl_action`.
The isotypic subspace is the sum of images of intertwiners from the fixed
irreducible subgroup type. The normalizer-equivariant tensor evaluation
identifies this subspace with the tensor product of its multiplicity and type.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Representation
open scoped TensorProduct MonoidAlgebra

variable {G F V : Type*} [Group G] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V]
  (H : Subgroup G) [H.Normal] (μ₀ : Representation ℂ G F) (τ : Representation ℂ G V)

/-- The isotypic subspace of the restricted normalizer representation is
the range of evaluation from the subgroup multiplicity tensor the fixed type.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
abbrev normalizerIsotypicSubrepresentation : Subrepresentation τ :=
  (normalizerMultiplicityEvaluationIntertwiner H μ₀ τ).range

local notation "S" => normalizerIsotypicSubrepresentation H μ₀ τ

/-- The evaluation range is the sum of the images of all subgroup intertwiners.
For an irreducible inducing representation these images are exactly zero and
the copies of the inducing representation.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem normalizerIsotypicSubrepresentation_eq_iSup_range :
    (S).toSubmodule =
      ⨆ f : IntertwiningMap (μ₀.comp H.subtype) (τ.comp H.subtype), f.toLinearMap.range := by
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    change normalizerMultiplicityEvaluation H μ₀ τ x ∈ _
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | tmul f w =>
      exact Submodule.mem_iSup_of_mem (normalizerMultiplicityEquivHom H μ₀ τ f) ⟨w, rfl⟩
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · refine iSup_le fun f ↦ ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨(normalizerMultiplicityEquivHom H μ₀ τ).symm f ⊗ₜ[ℂ] v, rfl⟩

private def isotypicInclusion : IntertwiningMap (S).toRepresentation τ :=
  ⟨(S).toSubmodule.subtype, fun _ ↦ rfl⟩

private def isotypicEvaluation : IntertwiningMap
    (normalizerTensorRepresentation H μ₀ (normalizerMultiplicityRepresentation H μ₀ τ))
    (S).toRepresentation :=
  ⟨(normalizerMultiplicityEvaluation H μ₀ τ).rangeRestrict, fun g ↦ by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (normalizerMultiplicityEvaluationIntertwiner H μ₀ τ).isIntertwining _ _ g x⟩

private theorem isotypicEvaluation_surjective : Function.Surjective (isotypicEvaluation H μ₀ τ) :=
  fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩

private def isotypicMultiplicityEquiv :
    NormalizerMultiplicity H μ₀ (S).toRepresentation ≃ₗ[ℂ] NormalizerMultiplicity H μ₀ τ :=
  LinearEquiv.ofBijective (normalizerMultiplicityMapLinear H μ₀ (isotypicInclusion H μ₀ τ))
    ⟨normalizerMultiplicityMap_injective H μ₀ _ Subtype.val_injective, fun f ↦ by
      let a := normalizerMultiplicityEquivHom H μ₀ τ f
      let aS : IntertwiningMap (μ₀.comp H.subtype) ((S).toRepresentation.comp H.subtype) :=
        ⟨a.toLinearMap.codRestrict (S).toSubmodule (fun v ↦ ⟨f ⊗ₜ[ℂ] v, rfl⟩), fun h ↦ by
          apply LinearMap.ext
          intro v
          apply Subtype.ext
          exact a.isIntertwining _ _ h v⟩
      refine ⟨(normalizerMultiplicityEquivHom H μ₀ (S).toRepresentation).symm aS, ?_⟩
      apply Subtype.ext
      rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation identifies the tensor product with the full isotypic subspace,
including when the fixed type has multiplicity zero.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
def normalizerIsotypicEvaluationEquiv [Finite H] [FiniteDimensional ℂ F] [FiniteDimensional ℂ V]
    [IsIrreducible (μ₀.comp H.subtype)] :
    Representation.Equiv
      (normalizerTensorRepresentation H μ₀ (normalizerMultiplicityRepresentation H μ₀ τ))
      (S).toRepresentation := by
  let δ : Representation ℂ H F := μ₀.comp H.subtype
  let ρ : Representation ℂ H (S).toSubmodule := (S).toRepresentation.comp H.subtype
  have hiso : IsIsotypicOfType ℂ[H] ρ.asModule δ.asModule := by
    apply isotypic_of_multiplicityEvaluation_surjective δ ρ
    intro v
    obtain ⟨x, hx⟩ := isotypicEvaluation_surjective H μ₀ τ v
    let e := (isotypicMultiplicityEquiv H μ₀ τ).symm.trans
      (normalizerMultiplicityEquivHom H μ₀ (S).toRepresentation)
    refine ⟨TensorProduct.congr e (LinearEquiv.refl ℂ F) x, ?_⟩
    rw [← hx]
    clear hx
    apply Subtype.ext
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f w =>
      change (e f w).val = f.val w
      exact congrArg (fun z : NormalizerMultiplicity H μ₀ τ ↦ z.val w)
        ((isotypicMultiplicityEquiv H μ₀ τ).apply_symm_apply f)
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  have hdim : Module.finrank ℂ (NormalizerMultiplicity H μ₀ τ ⊗[ℂ] F) =
      Module.finrank ℂ (S).toSubmodule := by
    rw [(TensorProduct.congr ((isotypicMultiplicityEquiv H μ₀ τ).symm.trans
      (normalizerMultiplicityEquivHom H μ₀ (S).toRepresentation)) (LinearEquiv.refl ℂ F)).finrank_eq]
    exact finrank_multiplicity_tensor_of_isotypic δ ρ hiso
  let ev := isotypicEvaluation H μ₀ τ
  have hs : Function.Surjective ev.toLinearMap := isotypicEvaluation_surjective H μ₀ τ
  have hi : Function.Injective ev.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℂ)
      (V := NormalizerMultiplicity H μ₀ τ ⊗[ℂ] F) (V₂ := ↥(S).toSubmodule)
      hdim (f := ev.toLinearMap)).mpr hs
  exact ev.ofBijective ⟨hi, hs⟩

end Langlands.RealCoveringGroups
