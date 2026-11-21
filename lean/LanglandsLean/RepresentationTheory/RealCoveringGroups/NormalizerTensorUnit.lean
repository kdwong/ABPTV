import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IsotypicEvaluation

/-!
# The normalizer tensor–multiplicity unit
The canonical inverse unit in ABPTV Lemma 10.2 is equivariant for the quotient action.
-/
noncomputable section
namespace Langlands.RealCoveringGroups
open Representation
open scoped TensorProduct
variable {G F E : Type*} [Group G]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup E] [Module ℂ E]
  (H : Subgroup G) [H.Normal] (μ : Representation ℂ G F)
  (σ : Representation ℂ (G ⧸ H) E)

/-- Restriction of the tensor construction acts trivially on the quotient factor.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerTensorRepresentation_restrict :
    (normalizerTensorRepresentation H μ σ).comp H.subtype =
      (Representation.trivial ℂ H E).tprod (μ.comp H.subtype) := by
  apply MonoidHom.ext
  intro h
  apply TensorProduct.ext
  apply LinearMap.ext
  intro e
  apply LinearMap.ext
  intro f
  change σ ((h : G) : G ⧸ H) e ⊗ₜ[ℂ] μ (h : G) f = e ⊗ₜ[ℂ] μ (h : G) f
  have hq : ((h : G) : G ⧸ H) = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
  simp [hq]

/-- The canonical unit sends `e` to the intertwiner `f ↦ e ⊗ f`.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerTensorUnit : E →ₗ[ℂ]
    NormalizerMultiplicity H μ (normalizerTensorRepresentation H μ σ) where
  toFun e :=
    ⟨TensorProduct.mk ℂ E F e, fun h => by
      ext f
      change σ ((h : G) : G ⧸ H) e ⊗ₜ[ℂ] μ (h : G) (μ (h : G)⁻¹ f) = e ⊗ₜ[ℂ] f
      have hq : ((h : G) : G ⧸ H) = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
      simp [hq]⟩
  map_add' e e' := by ext f; simp
  map_smul' c e := by ext f; simp

@[simp] theorem normalizerTensorUnit_apply (e : E) (f : F) :
    (normalizerTensorUnit H μ σ e).val f = e ⊗ₜ[ℂ] f := rfl

/-- The unit intertwines the given quotient action with the multiplicity quotient action.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerTensorUnitIntertwiner : IntertwiningMap σ
    (normalizerMultiplicityRepresentation H μ (normalizerTensorRepresentation H μ σ)) where
  toLinearMap := normalizerTensorUnit H μ σ
  isIntertwining' q := by
    refine QuotientGroup.induction_on q ?_
    intro g
    ext e f
    change σ (g : G ⧸ H) e ⊗ₜ[ℂ] f =
      σ (g : G ⧸ H) e ⊗ₜ[ℂ] μ g (μ g⁻¹ f)
    simp

/-- The unit is bijective by the tensor–Hom calculation for the fixed irreducible type.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerTensorUnit_bijective [Finite H]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
    [IsIrreducible (μ.comp H.subtype)] :
    Function.Bijective (normalizerTensorUnit H μ σ) := by
  let δ := μ.comp H.subtype
  let τ := normalizerTensorRepresentation H μ σ
  let r : IntertwiningMap δ (τ.comp H.subtype) ≃ₗ[ℂ]
      IntertwiningMap δ ((Representation.trivial ℂ H E).tprod δ) :=
    { toFun := fun f =>
        ⟨f.toLinearMap, fun h => by
          simpa only [τ, normalizerTensorRepresentation_restrict] using f.isIntertwining' h⟩
      invFun := fun f =>
        ⟨f.toLinearMap, fun h => by
          simpa only [τ, normalizerTensorRepresentation_restrict] using f.isIntertwining' h⟩
      left_inv := fun f => by ext v; rfl
      right_inv := fun f => by ext v; rfl
      map_add' := fun f g => by ext v; rfl
      map_smul' := fun c f => by ext v; rfl }
  let j := (normalizerMultiplicityEquivHom H μ τ).trans r
  have heq : (j.toLinearMap.comp (normalizerTensorUnit H μ σ)) =
      multiplicityTensorUnit (E := E) δ := by
    ext e f
    rfl
  have hb : Function.Bijective (j.toLinearMap.comp (normalizerTensorUnit H μ σ)) := by
    rw [heq]
    exact multiplicityTensorUnit_bijective δ
  constructor
  · intro e e' h
    exact hb.injective (congrArg j h)
  · intro f
    obtain ⟨e, he⟩ := hb.surjective (j f)
    exact ⟨e, j.injective he⟩

/-- The canonical quotient-equivariant tensor–multiplicity unit is an equivalence.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerTensorUnitEquiv [Finite H]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
    [IsIrreducible (μ.comp H.subtype)] :
    Representation.Equiv σ
      (normalizerMultiplicityRepresentation H μ (normalizerTensorRepresentation H μ σ)) :=
  (normalizerTensorUnitIntertwiner H μ σ).ofBijective
    (normalizerTensorUnit_bijective H μ σ)

end Langlands.RealCoveringGroups

