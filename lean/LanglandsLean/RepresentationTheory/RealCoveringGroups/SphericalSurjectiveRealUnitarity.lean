import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalJointSurjectiveComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedRestrictionUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantFormEquivalence

/-!
# Original spherical constituents and real forms under surjective comparison

The generated-algebra comparison supplies both original distinguished
constituents. Their original quotient actions are compared through the
actual real Lie equivalence and its complexification. Surjectivity identifies
the literal compact and real infinitesimal invariance conditions.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K K' L L' V W : Type*} [Group K] [Group K']
  [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local instance sphericalRealComparisonModule (Z : Type*) [AddCommGroup Z] [Module ℂ Z] :
    Module ℝ Z := Module.restrictScalars ℝ ℂ Z
local instance sphericalRealComparisonTower (Z : Type*) [AddCommGroup Z] [Module ℂ Z] :
    IsScalarTower ℝ ℂ Z := IsScalarTower.restrictScalars ℝ ℂ Z

private theorem exists_type_and_fixed_vector_of_trivial_multiplicity_one
    {H Z : Type*} [Group H] [AddCommGroup Z] [Module ℂ Z]
    (π : Representation ℂ H Z)
    (hmult : Module.finrank ℂ ((Representation.trivial ℂ H ℂ).IntertwiningMap π) = 1) :
    ∃ f : (Representation.trivial ℂ H ℂ).IntertwiningMap π,
      f ≠ 0 ∧ ∃ w : π.invariants, w ≠ 0 := by
  let F := (Representation.trivial ℂ H ℂ).IntertwiningMap π
  let typeNontrivial : Nontrivial F :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hmult]; decide)
  obtain ⟨f, hf⟩ := exists_ne (0 : F)
  have hfix : Module.finrank ℂ π.invariants = 1 :=
    (finrank_invariants_eq_finrank_intertwiningMap_trivial π).trans hmult
  let fixedNontrivial : Nontrivial π.invariants :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hfix]; decide)
  obtain ⟨w, hw⟩ := exists_ne (0 : π.invariants)
  exact ⟨f, hf, w, hw⟩

variable (ρ : Representation ℂ K V)
  (σ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
  (π : Representation ℂ K' W)
  (τ : (ℂ ⊗[ℝ] L') →ₗ⁅ℂ⁆ Module.End ℂ W)

local instance sphericalRealSourceAddCommGroup
    (P : Submodule (jointActionAlgebra ρ σ) V) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ σ) P
local instance sphericalRealTargetAddCommGroup
    (P : Submodule (jointActionAlgebra π τ) W) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra π τ) P

local notation "κ" => jointActionCompactHom ρ σ
local notation "κ'" => jointActionCompactHom π τ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Surjective compact comparison and the actual real Lie equivalence
preserve and reflect the original spherical constituent unitarity predicates.
The complex Lie equivalence is required to be the stated complexification.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_surjective_real_intertwining_equiv
    (q : K →* K') (hq : Function.Surjective q)
    (r : L ≃ₗ⁅ℝ⁆ L')
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L'))
    (hc : ∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X)
    (eV : Representation.Equiv ρ (π.comp q))
    (heV : ∀ X v, eV (σ X v) = τ (c X) (eV v))
    (hDtarget : HasDistinguishedJointTypeSubquotient
      (Representation.trivial ℂ K' ℂ) π τ) :
    IsUnitarizableDistinguishedConstituent ρ σ (Representation.trivial ℂ K ℂ) ↔
      IsUnitarizableDistinguishedConstituent π τ (Representation.trivial ℂ K' ℂ) := by
  have hDsource :=
    (hasDistinguishedJointTypeSubquotient_trivial_iff_of_surjective_intertwining_equiv
      ρ σ π τ q hq c.toLieHom c.surjective eV heV).mpr hDtarget
  have hsourceCopy := hDsource
  have htargetCopy := hDtarget
  obtain ⟨P, N, hP, hmultP, _⟩ := hsourceCopy
  obtain ⟨S, T, hS, hmultS, _⟩ := htargetCopy
  obtain ⟨fP, hfP, wP, hwP⟩ :=
    exists_type_and_fixed_vector_of_trivial_multiplicity_one
      (algebraActionRepresentation κ (P ⧸ N)) hmultP
  obtain ⟨fS, hfS, wS, hwS⟩ :=
    exists_type_and_fixed_vector_of_trivial_multiplicity_one
      (algebraActionRepresentation κ' (S ⧸ T)) hmultS
  obtain ⟨e, he⟩ := exists_equiv_spherical_subquotients_of_surjective_comparison
    ρ σ π τ q hq c.toLieHom c.surjective eV heV hDsource
    P N hP wP hwP S T hS wS hwS
  let dP := jointActionModuleLieHom ρ σ (P ⧸ N)
  let dS := jointActionModuleLieHom π τ (S ⧸ T)
  have heR (X : L) (v : P ⧸ N) :
      e (realLieAction dP X v) = ((realLieAction dS).comp r.toLieHom) X (e v) := by
    change e (dP (1 ⊗ₜ[ℝ] X) v) = dS (1 ⊗ₜ[ℝ] r X) (e v)
    rw [← hc (1 : ℂ) X]
    exact he (1 ⊗ₜ[ℝ] X) v
  have hsource := isUnitarizableDistinguishedConstituent_iff
    ρ σ (Representation.trivial ℂ K ℂ) hDsource P N hP fP hfP
  have hequiv := isUnitarizable_iff_of_intertwining_equiv e heR
  have hgroup := isUnitarizable_comp_iff_of_surjective q hq
    (algebraActionRepresentation κ' (S ⧸ T)) ((realLieAction dS).comp r.toLieHom)
  have hreal := isUnitarizable_comp_lieHom_iff_of_surjective r.toLieHom r.surjective
    (algebraActionRepresentation κ' (S ⧸ T)) (realLieAction dS)
  have htarget := isUnitarizableDistinguishedConstituent_iff
    π τ (Representation.trivial ℂ K' ℂ) hDtarget S T hS fS hfS
  exact hsource.trans (hequiv.trans (hgroup.trans (hreal.trans htarget.symm)))

end Langlands.RealCoveringGroups
