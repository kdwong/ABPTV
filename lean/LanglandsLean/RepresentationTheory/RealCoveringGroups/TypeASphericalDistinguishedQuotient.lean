import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalFixedLine
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADeterminantKernelAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientComparison

/-! # The distinguished spherical subquotient for the real general linear group -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] smoothFiniteCoinducedSubrepresentation normalizedInducingRepresentation
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iₒ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "𝔤" => GroupLieAlgebra Iₘ GL

local instance typeASphericalGeneralLinearRealModule
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance typeASphericalGeneralLinearScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The actual general linear spherical principal series has a distinguished
simple subquotient containing the trivial orthogonal type, with multiplicity one.

Blueprint: unitary_shimura.type_a_triangular_orthogonal_factors
-/
theorem hasDistinguished_typeASphericalGeneralLinearSubquotient (j : J)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    let F := smoothFiniteCoinducedSubrepresentation Iₘ (K).subtype (B).subtype σ
    let ρ : Representation ℂ K F.toSubmodule := F.toRepresentation
    let d := differentiatedInducedAction (I := Iₘ) (K).subtype (B).subtype σ
    HasDistinguishedJointTypeSubquotient (g := ℂ ⊗[ℝ] 𝔤) (W := F.toSubmodule)
      (Representation.trivial ℂ K ℂ) ρ d := by
  intro σ F ρ d
  let : AddCommGroup F.toSubmodule := Submodule.addCommGroup (R := ℂ)
    («M» := Representation.coindV (B).subtype σ) F.toSubmodule
  let : LieRing (Module.End ℂ F.toSubmodule) := LieRing.ofAssociativeRing
  let := typeAOrthogonalChartedSpace j
  let : CompactSpace (K : Type _) := compactSpace_typeAGeneralLinearOrthogonalSubgroup j
  have hs : IsSmoothLocallyFinite (I := Iₒ) («K» := K) (V := F.toSubmodule) ρ :=
    isSmoothLocallyFinite_smoothFiniteCoinduced Iₘ Iₒ (K).subtype (B).subtype σ
      (contMDiff_typeAOrthogonal_subtype j)
  have hdim : Module.finrank ℂ (Representation.invariants (k := ℂ) (G := K)
      (V := F.toSubmodule) ρ) = 1 :=
    finrank_typeASphericalOrthogonalInvariants j ν roots
  exact hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one
    (I := Iₒ) («K» := K) (g := ℂ ⊗[ℝ] 𝔤) (V := F.toSubmodule) ρ d hs hdim

end Langlands.RealCoveringGroups
