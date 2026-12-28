import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.ComplementarySeries

/-! # Complementary series and the unitary Shimura correspondence -/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

section ParameterFamily

variable {A L U : Type*} [AddCommGroup A] [Module ℝ A] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup U] [Module ℂ U] {W : (A →ₗ[ℝ] ℂ) → Type*}
  [∀ ν, AddCommGroup (W ν)] [∀ ν, Module ℂ (W ν)]

variable {A' K' L' U' : Type*} [AddCommGroup A'] [Module ℝ A'] [Group K']
  [LieRing L'] [LieAlgebra ℝ L'] [AddCommGroup U'] [Module ℂ U']
  {W' : (A' →ₗ[ℝ] ℂ) → Type*} [∀ η, AddCommGroup (W' η)] [∀ η, Module ℂ (W' η)]

/-- The set formulation of the unitary Shimura correspondence on the
distinguished subquotients of the two specified principal series families.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
def DistinguishedUnitaryShimuraCorrespondence (D : A' ≃ₗ[ℝ] A)
    (μ : Representation ℂ K U) (r : ∀ ν, Representation ℂ K (W ν))
    (d : ∀ ν, (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ (W ν))
    (μ' : Representation ℂ K' U') (r' : ∀ η, Representation ℂ K' (W' η))
    (d' : ∀ η, (ℂ ⊗[ℝ] L') →ₗ⁅ℂ⁆ Module.End ℂ (W' η)) : Prop :=
  Set.BijOn (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap)
    (distinguishedComplementarySeries μ r d) (distinguishedComplementarySeries μ' r' d')

end ParameterFamily

end Langlands.RealCoveringGroups
