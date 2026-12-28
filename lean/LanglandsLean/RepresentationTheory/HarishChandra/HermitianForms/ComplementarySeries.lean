import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.UnitarySubquotients
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantHermitianForms

/-!
# Complementary series of distinguished constituents

The actions of the distinguished constituents are supplied for each parameter.
The comparison is the transpose of the real Cartan isomorphism, acting on
complex-valued real-linear functionals by precomposition.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

section GivenFamily

variable {A A' K K' L L' : Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
  [Group K] [Group K'] [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
  {V : (A →ₗ[ℝ] ℂ) → Type*} {V' : (A' →ₗ[ℝ] ℂ) → Type*}
  [∀ ν, AddCommGroup (V ν)] [∀ ν, Module ℂ (V ν)]
  [∀ ν, Module ℝ (V ν)] [∀ ν, IsScalarTower ℝ ℂ (V ν)]
  [∀ η, AddCommGroup (V' η)] [∀ η, Module ℂ (V' η)]
  [∀ η, Module ℝ (V' η)] [∀ η, IsScalarTower ℝ ℂ (V' η)]

/-- The complementary series consists of the parameters at which the
specified distinguished constituent is unitarizable.

Blueprint: harish_chandra.joint_unitarity, unitary_shimura.complementary_series_of_constituents
-/
def complementarySeries (ρ : ∀ ν, Representation ℂ K (V ν))
    (σ : ∀ ν, L →ₗ⁅ℝ⁆ Module.End ℂ (V ν)) : Set (A →ₗ[ℝ] ℂ) :=
  {ν | IsUnitarizable (ρ ν) (σ ν)}

end GivenFamily

variable {K : Type*} [Group K]

section ParameterFamily

variable {A L U : Type*} [AddCommGroup A] [Module ℝ A] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup U] [Module ℂ U] {W : (A →ₗ[ℝ] ℂ) → Type*}
  [∀ ν, AddCommGroup (W ν)] [∀ ν, Module ℂ (W ν)]

/-- The complementary series obtained directly from a family of principal
series actions and its prescribed compact type. For each parameter the
unitarizability test is on the simple subquotient containing that type.

Blueprint: harish_chandra.joint_unitarity, unitary_shimura.distinguished_constituent_actions
-/
def distinguishedComplementarySeries (μ : Representation ℂ K U)
    (r : ∀ ν, Representation ℂ K (W ν))
    (d : ∀ ν, (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ (W ν)) : Set (A →ₗ[ℝ] ℂ) :=
  {ν | IsUnitarizableDistinguishedConstituent (r ν) (d ν) μ}

end ParameterFamily

end Langlands.RealCoveringGroups
