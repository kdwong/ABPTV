import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieRegularity
import LanglandsLean.AlgebraicGroups.RootData.LieRootSystem
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.LinearAlgebra.RootSystem.Base

/-! # Subgroup Lie algebras and Borel positive systems

The inclusion of a Lie subgroup identifies its tangent Lie algebra with
the range of its differential. The roots of a Borel subalgebra are the
roots whose root spaces lie in that subalgebra.
-/

noncomputable section

open scoped Manifold ContDiff
open LieAlgebra LieModule Module

namespace Langlands.RealCoveringGroups

section Subgroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]
  [ChartedSpace H G]
  (S : Subgroup G)
  {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace J]
  {IS : ModelWithCorners ℝ F J} [ChartedSpace J S]

private def subgroupInclusionDerivative :
    GroupLieAlgebra IS S →ₗ[ℝ] GroupLieAlgebra I G :=
  (mfderiv IS I S.subtype (1 : S)).toLinearMap

/-- A supplied Lie subalgebra is the Lie algebra of the actual subgroup when
the actual subtype inclusion is smooth, has injective derivative at the
identity, and has precisely that subalgebra as its derivative range.

Blueprint: harish_chandra.cartan_and_roots, unitary_shimura.notation
-/
def IsSubgroupLieAlgebra [LieGroup I ∞ G] [LieGroup IS ∞ S] [CompleteSpace F]
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) : Prop :=
  ContMDiff IS I ∞ S.subtype ∧
    Function.Injective (subgroupInclusionDerivative (I := I) (IS := IS) S) ∧
    LinearMap.range (subgroupInclusionDerivative (I := I) (IS := IS) S) = a.toSubmodule

variable [LieGroup I ∞ G] [LieGroup IS ∞ S] [CompleteSpace F]

/-- The actual derivative of the inclusion identifies the tangent space of
the subgroup with its specified Lie subalgebra range.

Blueprint: harish_chandra.cartan_and_roots, unitary_shimura.notation
-/
def subgroupLieAlgebraEquiv {a : LieSubalgebra ℝ (GroupLieAlgebra I G)}
    (ha : IsSubgroupLieAlgebra (I := I) (IS := IS) S a) :
    GroupLieAlgebra IS S ≃ₗ[ℝ] a :=
  (LinearEquiv.ofInjective (subgroupInclusionDerivative (I := I) (IS := IS) S)
    ha.2.1).trans (LinearEquiv.ofEq _ _ ha.2.2)

/-- The identification with the subgroup Lie algebra is literally the actual
derivative of the subtype inclusion.

Blueprint: unitary_shimura.notation
-/
@[simp] theorem subgroupLieAlgebraEquiv_apply
    {a : LieSubalgebra ℝ (GroupLieAlgebra I G)}
    (ha : IsSubgroupLieAlgebra (I := I) (IS := IS) S a) (X : GroupLieAlgebra IS S) :
    (subgroupLieAlgebraEquiv S ha X : GroupLieAlgebra I G) =
      mfderiv IS I S.subtype (1 : S) X := by
  simp only [subgroupLieAlgebraEquiv, LinearEquiv.trans_apply]
  rfl

end Subgroup

section Roots

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The roots contained in a specified Lie subalgebra are those whose actual
root spaces lie in that subalgebra. No positivity property is asserted for an
arbitrary subalgebra.

Blueprint: harish_chandra.cartan_and_roots, unitary_shimura.notation
-/
def rootsInLieSubalgebra [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (b : LieSubalgebra ℝ L) : Set a.root :=
  {α | (rootSpace a α.1).toSubmodule ≤ b.toSubmodule}

variable [FiniteDimensional ℝ L] [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

/-- A base of the existing root system is positive for the specified Borel
Lie algebra when its positive roots are exactly the roots whose actual root
spaces are contained in that Lie algebra. Existence is not asserted.

Blueprint: harish_chandra.cartan_and_roots, unitary_shimura.notation
-/
def IsBorelPositiveSystem (b : LieSubalgebra ℝ L) (β : (IsKilling.rootSystem a).Base) : Prop :=
  ∀ α : a.root, β.IsPos α ↔ α ∈ rootsInLieSubalgebra a b

end Roots

end Langlands.RealCoveringGroups
