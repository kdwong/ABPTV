import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation82b
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviLinearFactorComparison

/-! # Equation (8.4) at the restricted simple-factor parameters -/

noncomputable section

open LieAlgebra LieModule RealCoveringGroup Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tangentFiniteDimensional

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨ENat.LEInfty.minSmoothness_le_infty⟩

/-- Unitarizability of the distinguished constituent of the given
normalized principal series at the specified parameter.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
abbrev normalizedPrincipalSeriesUnitarizable
    {G F A M V W : Type*} [Group G] [Group M] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W]
    (B K : Subgroup G) (m : B →* M) (ℓ : B →* Multiplicative A)
    (δ : Representation ℂ M V) (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (μ : Representation ℂ K W) : Prop :=
  let P := normalizedPrincipalSeries 𝓘(ℝ, F) B K m ℓ δ roots ν
  letI : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra 𝓘(ℝ, F) G) P.toRepresentation
    (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) B K m ℓ δ roots ν) μ

/-- The real-parameter correspondence on the prescribed connected
simple double cover, in its normalized Borel coordinates. The endpoint
and differential conditions are those of its normalized compact
rotations.

Blueprint: unitary_shimura.complex_parameter_reduction
-/
abbrev RealGenuineSphericalComparison
    {G E FE EK A A' I : Type*} [Group G] [Group E] [TopologicalSpace E]
    [NormedAddCommGroup FE] [NormedSpace ℝ FE] [CompleteSpace FE] [FiniteDimensional ℝ FE]
    [ChartedSpace FE E] [LieGroup 𝓘(ℝ, FE) ∞ E]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
    (D : AlgebraicDoubleCover G E) (B K : Subgroup G)
    [ChartedSpace EK (D.preimage K)]
    (e : I → D.preimage (B ⊓ K))
    (v : I → GroupLieAlgebra 𝓘(ℝ, EK) (D.preimage K))
    (m : D.preimage B →* D.preimage (B ⊓ K)) (ℓ : B →* Multiplicative A)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (D₀ : A' →ₗ[ℝ] A) (S : Set (A' →ₗ[ℝ] ℂ)) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
      (δ : Representation ℂ (D.preimage (B ⊓ K)) V)
      (κ : Representation ℂ (D.preimage K) V)
      (hκ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance κ),
      Representation.IsIrreducible δ →
      (∀ i, ¬ Module.End.HasEigenvalue (δ (e i)) (-1)) →
      (preimageCover D K).IsGenuine κ → Representation.IsIrreducible κ →
      κ.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_right)) = δ →
      HasRepresentationLevelAtMost inferInstance κ hκ v (1 / 2) →
      ∀ ν : A →ₗ[ℝ] ℂ, (∀ x, (ν x).im = 0) →
        (normalizedPrincipalSeriesUnitarizable (F := FE) (D.preimage B) (D.preimage K) m
          (ℓ.comp (D.proj.subgroupComap B)) δ roots ν κ ↔ ν.comp D₀ ∈ S)

end Langlands.RealCoveringGroups
