import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.HarishChandraCharacterEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.OriginalCartanWeyl

/-! # Infinitesimal characters in real inducing coordinates -/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the complexified Cartan gives a normalized inducing
parameter after subtraction of the normalization shift. -/
theorem exists_normalizedParameter_of_infinitesimalCharacter
    {L A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [IsKilling ℂ (ℂ ⊗[ℝ] L)] [AddCommGroup A] [Module ℝ A]
    (b : LieSubalgebra ℝ L) [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (eA : b ≃ₗ[ℝ] A) (ρ : A →ₗ[ℝ] ℂ)
    (H : complexifiedLieSubalgebra b)
    (hreg : ∀ α : (complexifiedLieSubalgebra b).root, (α.1 H).re ≠ 0)
    (pHC : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (complexifiedLieSubalgebra b))
    (hpHC : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)),
      (z : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)) -
        TauCeti.UniversalEnvelopingAlgebra.map ℂ (complexifiedLieSubalgebra b).incl (pHC z) ∈
        Submodule.span ℂ {u | ∃ (X : positiveRootSubalgebra (complexifiedLieSubalgebra b) H)
          (v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)),
          u = UniversalEnvelopingAlgebra.ι ℂ (X : ℂ ⊗[ℝ] L) * v})
    (η : (A →ₗ[ℝ] ℂ) → (complexifiedLieSubalgebra b →ₗ⁅ℂ⁆ ℂ))
    (hη : ∀ (ν : A →ₗ[ℝ] ℂ) (X : b) (Z : complexifiedLieSubalgebra b),
      (Z : ℂ ⊗[ℝ] L) = 1 ⊗ₜ[ℝ] (X : L) → η ν Z = (ν + ρ) (eA X)) :
    Function.Surjective (fun ν ↦ (UniversalEnvelopingAlgebra.lift ℂ (η ν)).comp pHC) := by
  intro χ
  obtain ⟨ξ, hξ⟩ := exists_cartan_evaluation_of_infinitesimalCharacter
    (complexifiedLieSubalgebra b) H hreg pHC hpHC χ
  let F := complexifiedCartanParameterRestriction b eA
  let ν := F ξ.toLinearMap - ρ
  have hF : F (η ν).toLinearMap = ν + ρ := by
    ext x
    let X := eA.symm x
    let Z := realTensorCartanInclusion b X
    change η ν Z = (ν + ρ) x
    rw [hη ν X Z (realTensorCartanInclusion_coe b X)]
    exact congrArg (ν + ρ) (eA.apply_symm_apply x)
  have hEq : (η ν).toLinearMap = ξ.toLinearMap :=
    (complexifiedCartanParameterRestriction_injective b eA) (hF.trans (sub_add_cancel _ _))
  have hEq' : η ν = ξ := LieHom.ext fun Z ↦ DFunLike.congr_fun hEq Z
  refine ⟨ν, ?_⟩
  change (UniversalEnvelopingAlgebra.lift ℂ (η ν)).comp pHC = χ
  rwa [hEq']

end Langlands.RealCoveringGroups
