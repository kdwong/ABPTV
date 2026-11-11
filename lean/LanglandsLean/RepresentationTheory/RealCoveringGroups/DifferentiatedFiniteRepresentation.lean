import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationLieDifferential

/-!
# The differentiated finite-dimensional representation

Home node: unitary_shimura.differentiated_finite_representation.
The underlying linear maps are the existing actual orbit differential
and its existing complex-linear extension. The proved bracket identities
supply their Lie homomorphism fields.

The real scalar action on complex endomorphisms is the restriction of
complex scalars. Its agreement with the given compatible real action
is the existing algebraMap_smul identity.
-/

noncomputable section

open Module
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

attribute [local instance] finiteRepresentationEndRealAlgebra

/-- The differentiated representation has the actual orbit differential
as its underlying real-linear map.

Blueprint: unitary_shimura.differentiated_finite_representation
-/
def finiteRepresentationLieHom (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    GroupLieAlgebra I K →ₗ⁅ℝ⁆ Module.End ℂ V where
  toFun := finiteRepresentationDifferential hV ρ hρ
  map_add' x y := (finiteRepresentationDifferential hV ρ hρ).map_add x y
  map_smul' r x := by
    ext v
    rw [map_smul]
    change r • finiteRepresentationDifferential hV ρ hρ x v =
      (r : ℂ) • finiteRepresentationDifferential hV ρ hρ x v
    rw [show (r : ℂ) = algebraMap ℝ ℂ r from rfl, algebraMap_smul]
  map_lie' {x y} := finiteRepresentationDifferential_map_lie hV ρ hρ x y

/-- Complexification of the differentiated representation retains the
existing complex-linear extension of the actual orbit differential.

Blueprint: unitary_shimura.differentiated_finite_representation
-/
def complexifiedFiniteRepresentationLieHom
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    (ℂ ⊗[ℝ] GroupLieAlgebra I K) →ₗ⁅ℂ⁆ Module.End ℂ V where
  toLinearMap := complexifiedFiniteRepresentationDifferential hV ρ hρ
  map_lie' {x y} := complexifiedFiniteRepresentationDifferential_map_lie hV ρ hρ x y

/-- Evaluation of the differentiated representation is the original
real orbit differential.

Blueprint: unitary_shimura.differentiated_finite_representation
-/
@[simp] theorem finiteRepresentationLieHom_apply
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) (X : GroupLieAlgebra I K) :
    finiteRepresentationLieHom hV ρ hρ X = finiteRepresentationDifferential hV ρ hρ X := rfl

/-- Evaluation of the complexified differentiated representation is the
original complexified orbit differential.

Blueprint: unitary_shimura.differentiated_finite_representation
-/
@[simp] theorem complexifiedFiniteRepresentationLieHom_apply
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (z : ℂ ⊗[ℝ] GroupLieAlgebra I K) :
    complexifiedFiniteRepresentationLieHom hV ρ hρ z =
      complexifiedFiniteRepresentationDifferential hV ρ hρ z := rfl

end Langlands.RealCoveringGroups
