import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSphericalAmbientCoefficients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedCoefficientUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientComparison

/-!
# Distinguished unitarity from the original ambient spherical coefficients

Both original distinguished constituents and their normalized quotient
functionals are derived. Their coefficients are computed on the original
ambient carriers. The actual equality of those ambient coefficients gives
the original distinguished unitarity equivalence.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H K L V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [ChartedSpace H K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local instance ambientUnitarityRealModule (Z : Type*) [AddCommGroup Z] [Module ℂ Z] :
    Module ℝ Z := Module.restrictScalars ℝ ℂ Z
local instance ambientUnitarityRealTower (Z : Type*) [AddCommGroup Z] [Module ℂ Z] :
    IsScalarTower ℝ ℂ Z := IsScalarTower.restrictScalars ℝ ℂ Z

variable (ρ : Representation ℂ K V) (σ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
  (π : Representation ℂ K W) (τ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W)

local instance ambientUnitaritySourceSubmoduleAddCommGroup
    (P : Submodule (jointActionAlgebra ρ σ) V) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ σ) P
local instance ambientUnitarityTargetSubmoduleAddCommGroup
    (S : Submodule (jointActionAlgebra π τ) W) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra π τ) S

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- Equal original ambient spherical coefficients give equivalence of
the original distinguished unitarity predicates. The quotient choices,
their normalized functionals and distinguished existence are derived.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_equal_ambient_coefficients
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (hπ : IsSmoothLocallyFinite (I := I) π)
    (hdimV : Module.finrank ℂ ρ.invariants = 1)
    (hdimW : Module.finrank ℂ π.invariants = 1)
    (v : ρ.invariants) (w : π.invariants) (hv : v ≠ 0) (hw : w ≠ 0)
    (lV : V →ₗ[ℂ] ℂ) (lW : W →ₗ[ℂ] ℂ)
    (hlV : lV (v : V) = 1) (hlW : lW (w : W) = 1)
    (hKV : ∀ (k : K) (x : V), lV (ρ k x) = lV x)
    (hKW : ∀ (k : K) (x : W), lW (π k x) = lW x) :
    let q₁ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
    let q₂ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom π τ) (jointActionLieHom π τ))
    (∀ r : FreeAlgebra ℂ (K ⊕ (ℂ ⊗[ℝ] L)),
      lV (q₁ r • (v : V)) = lW (q₂ r • (w : W))) →
    (IsUnitarizableDistinguishedConstituent ρ σ (Representation.trivial ℂ K ℂ) ↔
      IsUnitarizableDistinguishedConstituent π τ (Representation.trivial ℂ K ℂ)) := by
  dsimp only
  intro hcoeff
  let q₁ := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
  let q₂ := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom π τ) (jointActionLieHom π τ))
  have hD₁ := hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one
    ρ σ hρ hdimV
  have hD₂ := hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one
    π τ hπ hdimW
  obtain ⟨P, N, hP, hmultP, _⟩ := hD₁
  obtain ⟨S, T, hS, hmultS, _⟩ := hD₂
  let F := (Representation.trivial ℂ K ℂ).IntertwiningMap
    (algebraActionRepresentation (jointActionCompactHom ρ σ) (P ⧸ N))
  let F' := (Representation.trivial ℂ K ℂ).IntertwiningMap
    (algebraActionRepresentation (jointActionCompactHom π τ) (S ⧸ T))
  let : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hmultP]; decide)
  let : Nontrivial F' := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hmultS]; decide)
  obtain ⟨f, hf⟩ := exists_ne (0 : F)
  obtain ⟨f', hf'⟩ := exists_ne (0 : F')
  obtain ⟨lP, ⟨hlP, hKP⟩, _⟩ :=
    existsUnique_normalized_functional_original_spherical_subquotient ρ σ hρ hdimV P N f hf
  obtain ⟨lS, ⟨hlS, hKS⟩, _⟩ :=
    existsUnique_normalized_functional_original_spherical_subquotient π τ hπ hdimW S T f' hf'
  have hPcoeff := original_sphericalSubquotient_coefficients_eq_ambient
    ρ σ hρ hdimV v hv P N f hf lV lP hlV hlP hKV hKP
  have hScoeff := original_sphericalSubquotient_coefficients_eq_ambient
    π τ hπ hdimW w hw S T f' hf' lW lS hlW hlS hKW hKS
  have hquotientCoefficients (r : FreeAlgebra ℂ (K ⊕ (ℂ ⊗[ℝ] L))) :
      lP (q₁ r • f 1) = lS (q₂ r • f' 1) :=
    (hPcoeff (q₁ r)).trans ((hcoeff r).trans (hScoeff (q₂ r)).symm)
  apply isUnitarizableDistinguishedConstituent_iff_of_equal_cyclic_coefficients
    ρ σ π τ
      (hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one ρ σ hρ hdimV)
      (hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one π τ hπ hdimW)
      P N S T hP hS f f' hf hf' lP lS hlP hlS
  exact hquotientCoefficients

end Langlands.RealCoveringGroups
