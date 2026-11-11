import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSubquotientCoefficientComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantFormEquivalence

/-!
# The original distinguished unitarity predicates from cyclic coefficients

The actual simple quotient representatives and their actual trivial-type
intertwiners are retained. Equality of normalized coefficients over the
common free algebra gives their original compact and complex Lie
equivalence. Its real infinitesimal identity preserves positive forms.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ K V) (σ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
  (π : Representation ℂ K W) (τ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W)

local instance coefficientUnitarityRealModule (Z : Type*) [AddCommGroup Z] [Module ℂ Z] :
    Module ℝ Z := Module.restrictScalars ℝ ℂ Z
local instance coefficientUnitarityRealTower (Z : Type*) [AddCommGroup Z] [Module ℂ Z] :
    IsScalarTower ℝ ℂ Z := IsScalarTower.restrictScalars ℝ ℂ Z
local instance coefficientUnitaritySourceAddCommGroup
    (P : Submodule (jointActionAlgebra ρ σ) V) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ σ) P
local instance coefficientUnitarityTargetAddCommGroup
    (S : Submodule (jointActionAlgebra π τ) W) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra π τ) S

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Equality of the actual normalized spherical coefficients on the
original quotient representatives preserves both original distinguished
unitarity predicates, including their actual real infinitesimal actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_equal_cyclic_coefficients
    (hD₁ : HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ) ρ σ)
    (hD₂ : HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ) π τ)
    (P : Submodule (jointActionAlgebra ρ σ) V)
    (N : Submodule (jointActionAlgebra ρ σ) P)
    (S : Submodule (jointActionAlgebra π τ) W)
    (T : Submodule (jointActionAlgebra π τ) S)
    (hP : IsSimpleModule (jointActionAlgebra ρ σ) (P ⧸ N))
    (hS : IsSimpleModule (jointActionAlgebra π τ) (S ⧸ T))
    (f : (Representation.trivial ℂ K ℂ).IntertwiningMap
      (algebraActionRepresentation (jointActionCompactHom ρ σ) (P ⧸ N)))
    (f' : (Representation.trivial ℂ K ℂ).IntertwiningMap
      (algebraActionRepresentation (jointActionCompactHom π τ) (S ⧸ T)))
    (hf : f ≠ 0) (hf' : f' ≠ 0)
    (lV : (P ⧸ N) →ₗ[ℂ] ℂ) (lW : (S ⧸ T) →ₗ[ℂ] ℂ)
    (hlV : lV (f 1) = 1) (hlW : lW (f' 1) = 1) :
    let q₁ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
    let q₂ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom π τ) (jointActionLieHom π τ))
    (∀ r : FreeAlgebra ℂ (K ⊕ (ℂ ⊗[ℝ] L)),
      lV (q₁ r • f 1) = lW (q₂ r • f' 1)) →
    (IsUnitarizableDistinguishedConstituent ρ σ (Representation.trivial ℂ K ℂ) ↔
      IsUnitarizableDistinguishedConstituent π τ (Representation.trivial ℂ K ℂ)) := by
  dsimp only
  intro hcoeff
  obtain ⟨e, heLie, _, _⟩ :=
    exists_equiv_original_subquotients_of_equal_cyclic_coefficients
      ρ σ π τ P N S T hP hS (f 1) (f' 1) lV lW hlV hlW hcoeff
  rw [isUnitarizableDistinguishedConstituent_iff ρ σ (Representation.trivial ℂ K ℂ)
      hD₁ P N hP f hf,
    isUnitarizableDistinguishedConstituent_iff π τ (Representation.trivial ℂ K ℂ)
      hD₂ S T hS f' hf']
  apply isUnitarizable_iff_of_intertwining_equiv e
  intro X v
  exact heLie (1 ⊗ₜ[ℝ] X) v

end Langlands.RealCoveringGroups
