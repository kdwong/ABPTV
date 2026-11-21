import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerTensorIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityMap
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactExtension

/-! # Contravariant multiplicity and irreducibility of the spin table rows -/

noncomputable section

open Representation
open scoped MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

variable {N K V F W : Type*} [Group N] [Group K]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- An equivalence with a normalizer tensor product identifies the
contravariant multiplicity with the dual of the Weyl factor. When that
factor is irreducible, the compact representation is irreducible. -/
theorem typeDSpinRow_irreducible_and_multiplicity
    (D : Subgroup N) [D.Normal] [Finite D] (i : N →* K)
    (μ₀ : Representation ℂ K F) (μ : Representation ℂ K V)
    (σ : Representation ℂ (N ⧸ D) W)
    [IsIrreducible ((μ₀.comp i).comp D.subtype)] [IsIrreducible σ]
    (T : Representation.Equiv (normalizerTensorRepresentation D (μ₀.comp i) σ) (μ.comp i)) :
    IsIrreducible μ ∧
    IsIsotypicOfType ℂ[D] (Representation.asModule ((μ.comp i).comp D.subtype))
      (Representation.asModule ((μ₀.comp i).comp D.subtype)) ∧
    Nonempty (Representation.Equiv (normalizerMultiplicityRepresentation D (μ.comp i) (μ₀.comp i))
      σ.dual) := by
  let ρ₀ := μ₀.comp i
  let ρ := μ.comp i
  let R := normalizerTensorRepresentation D ρ₀ σ
  let δ := ρ₀.comp D.subtype
  letI : IsIrreducible R := normalizerTensorRepresentation_irreducible D ρ₀ σ
  letI : IsIrreducible ρ := irreducible_of_representationEquiv T.symm
  refine ⟨isIrreducible_of_restriction μ i, ?_, ?_⟩
  · have hR : IsIsotypicOfType ℂ[D] (Representation.asModule (R.comp D.subtype))
        (Representation.asModule δ) := by
      dsimp only [R]
      rw [normalizerTensorRepresentation_restrict]
      exact isotypic_of_multiplicityEvaluation_surjective δ _
        (multiplicityEvaluation_tensor_surjective (E := W) δ)
    let e : Representation.Equiv (ρ.comp D.subtype) (R.comp D.subtype) :=
      Representation.Equiv.mk T.symm.toLinearEquiv (fun g ↦ T.symm.isIntertwining' g.val)
    let a := IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
    exact hR.of_injective a e.injective
  · let U := (normalizerTensorUnitEquiv D ρ₀ σ).trans (normalizerMultiplicityEquiv D ρ₀ T)
    let e : Representation.Equiv (normalizerMultiplicityRepresentation D ρ₀ ρ).dual σ.dual :=
      Representation.Equiv.mk U.toLinearEquiv.dualMap (fun g ↦ by
        ext l w
        exact congrArg l (U.toIntertwiningMap.isIntertwining _ _ g⁻¹ w).symm)
    exact ⟨(normalizerMultiplicityDualEquiv D ρ₀ ρ).trans e⟩

end Langlands.RealCoveringGroups
