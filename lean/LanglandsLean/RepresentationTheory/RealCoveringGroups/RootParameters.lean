import LanglandsLean.AlgebraicGroups.RootData.LieRootSystem
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.RepresentationTheory.Basic

/-!
# Actual subgroup Lie algebras and complex root parameters

The home node is `unitary_shimura.notation`, in
`RepresentationTheory.RealCoveringGroups`.

The subgroup topology is the existing subtype topology. A supplied Lie algebra
subalgebra is identified with the range of the actual derivative of the actual
subgroup inclusion. No independent linear inclusion is supplied. The resulting
linear equivalence identifies parameters on the actual subgroup tangent space
with parameters on that same range.

The roots, coroots, and Weyl group are Mathlib's canonical construction for the
specified splitting Cartan subalgebra of the actual ambient Lie algebra. Roots
attached to a Borel Lie algebra are defined by literal root-space containment.
The assertion that this subset is a positive system is a separate theorem.

## Conversion glossary

The private inclusion derivative is the existing `mfderiv`, regarded as a
linear map between tangent spaces at the identities using `S.subtype 1 = 1`.
The range identification uses only `LinearEquiv.ofInjective` and
`LinearEquiv.ofEq`. Parameter transport uses `LinearEquiv.congrLeft` and
`LinearEquiv.conjRingEquiv`. The complex Weyl action uses `LinearMap.lcomp`
with the existing contravariant coweight map, hence is the conventional
inverse-pullback action.

These are conditional definitions on the given carriers and their supplied
compatible Lie structures. Existence of these structures and their relation to
the algebraic real-point construction are not asserted here.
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

local instance [LieGroup I ∞ G] : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

private def subgroupInclusionDerivative :
    GroupLieAlgebra IS S →ₗ[ℝ] GroupLieAlgebra I G :=
  (mfderiv IS I S.subtype (1 : S)).toLinearMap

/-- A supplied Lie subalgebra is the Lie algebra of the actual subgroup when
the actual subtype inclusion is smooth, has injective derivative at the
identity, and has precisely that subalgebra as its derivative range.

Blueprint: unitary_shimura.notation
-/
def IsSubgroupLieAlgebra [LieGroup I ∞ G] [LieGroup IS ∞ S] [CompleteSpace F]
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) : Prop :=
  ContMDiff IS I ∞ S.subtype ∧
    Function.Injective (subgroupInclusionDerivative (I := I) (IS := IS) S) ∧
    LinearMap.range (subgroupInclusionDerivative (I := I) (IS := IS) S) = a.toSubmodule

variable [LieGroup I ∞ G] [LieGroup IS ∞ S] [CompleteSpace F]

/-- The actual derivative of the inclusion identifies the tangent space of
the subgroup with its specified Lie subalgebra range.

Blueprint: unitary_shimura.notation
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

/-- Pullback along the actual subgroup differential identifies complex-valued
real-linear parameters on the subgroup tangent space and on its image.

Blueprint: unitary_shimura.notation
-/
def subgroupParameterEquiv {a : LieSubalgebra ℝ (GroupLieAlgebra I G)}
    (ha : IsSubgroupLieAlgebra (I := I) (IS := IS) S a) :
    (GroupLieAlgebra IS S →ₗ[ℝ] ℂ) ≃ₗ[ℂ] (a →ₗ[ℝ] ℂ) :=
  LinearEquiv.congrLeft ℂ ℂ (subgroupLieAlgebraEquiv S ha)

/-- Evaluation of parameter transport uses the inverse of the actual
subgroup differential equivalence.

Blueprint: unitary_shimura.notation
-/
@[simp] theorem subgroupParameterEquiv_apply
    {a : LieSubalgebra ℝ (GroupLieAlgebra I G)}
    (ha : IsSubgroupLieAlgebra (I := I) (IS := IS) S a)
    (ν : GroupLieAlgebra IS S →ₗ[ℝ] ℂ) (X : a) :
    subgroupParameterEquiv S ha ν X = ν ((subgroupLieAlgebraEquiv S ha).symm X) := rfl

end Subgroup

section Roots

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The roots contained in a specified Lie subalgebra are those whose actual
root spaces lie in that subalgebra. No positivity property is asserted for an
arbitrary subalgebra.

Blueprint: unitary_shimura.notation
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

Blueprint: unitary_shimura.notation
-/
def IsBorelPositiveSystem (b : LieSubalgebra ℝ L) (β : (IsKilling.rootSystem a).Base) : Prop :=
  ∀ α : a.root, β.IsPos α ↔ α ∈ rootsInLieSubalgebra a b

/-- The complex Weyl representation on real-linear Cartan parameters is
precomposition with the canonical contravariant coweight map.

Blueprint: unitary_shimura.notation
-/
def complexParameterRepresentation :
    Representation ℂ (IsKilling.rootSystem a).weylGroup (a →ₗ[ℝ] ℂ) where
  toFun w := LinearMap.lcomp ℂ ℂ
    (RootPairing.Equiv.coweightEquiv (IsKilling.rootSystem a) (IsKilling.rootSystem a)
      w.1).toLinearMap
  map_one' := by
    ext ν X
    rfl
  map_mul' u v := by
    ext ν X
    rfl

/-- Evaluation of the complex parameter action is the conventional inverse
pullback, expressed by Mathlib's existing contravariant coweight map.

Blueprint: unitary_shimura.notation
-/
@[simp] theorem complexParameterRepresentation_apply
    (w : (IsKilling.rootSystem a).weylGroup) (ν : a →ₗ[ℝ] ℂ) (X : a) :
    complexParameterRepresentation a w ν X = ν
      (RootPairing.Equiv.coweightEquiv (IsKilling.rootSystem a) (IsKilling.rootSystem a) w.1 X) :=
  rfl

/-- A root reflection acts on complex parameters by the literal root-coroot
reflection formula.

Blueprint: unitary_shimura.notation
-/
theorem complexParameterRepresentation_reflection_apply
    (α : a.root) (ν : a →ₗ[ℝ] ℂ) (X : a) :
    complexParameterRepresentation a (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α)
      ν X = ν X - α.1 X • ν (IsKilling.coroot α.1) := by
  simp [complexParameterRepresentation, RootPairing.weylGroup.ofIdx,
    RootPairing.Equiv.reflection_coweightEquiv, RootPairing.coreflection_apply]

end Roots

section SubgroupRoots

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G]
  (S : Subgroup G)
  {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [TopologicalSpace J]
  {IS : ModelWithCorners ℝ F J} [ChartedSpace J S] [LieGroup IS ∞ S]

local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

variable [FiniteDimensional ℝ (GroupLieAlgebra I G)] [IsKilling ℝ (GroupLieAlgebra I G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra I G)}
  [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra I G)]

/-- The canonical Weyl action on parameters of the actual subgroup tangent
space is transported by the actual differential identification.

Blueprint: unitary_shimura.notation
-/
def subgroupComplexParameterRepresentation
    (ha : IsSubgroupLieAlgebra (I := I) (IS := IS) S a) :
    Representation ℂ (IsKilling.rootSystem a).weylGroup (GroupLieAlgebra IS S →ₗ[ℝ] ℂ) :=
  ((subgroupParameterEquiv S ha).symm.conjRingEquiv.toMonoidHom).comp
    (complexParameterRepresentation a)

/-- The transported Weyl action evaluates by the actual subgroup
differential and the canonical contravariant Cartan map.

Blueprint: unitary_shimura.notation
-/
theorem subgroupComplexParameterRepresentation_apply
    (ha : IsSubgroupLieAlgebra (I := I) (IS := IS) S a)
    (w : (IsKilling.rootSystem a).weylGroup) (ν : GroupLieAlgebra IS S →ₗ[ℝ] ℂ)
    (X : GroupLieAlgebra IS S) :
    subgroupComplexParameterRepresentation S ha w ν X =
      ν ((subgroupLieAlgebraEquiv S ha).symm
        (RootPairing.Equiv.coweightEquiv (IsKilling.rootSystem a) (IsKilling.rootSystem a) w.1
          (subgroupLieAlgebraEquiv S ha X))) := rfl

/-- The root-reflection formula for parameters on the actual subgroup
tangent space uses the actual differential identification and its inverse.

Blueprint: unitary_shimura.notation
-/
theorem subgroupComplexParameterRepresentation_reflection_apply
    (ha : IsSubgroupLieAlgebra (I := I) (IS := IS) S a)
    (α : a.root) (ν : GroupLieAlgebra IS S →ₗ[ℝ] ℂ) (X : GroupLieAlgebra IS S) :
    subgroupComplexParameterRepresentation S ha
      (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α) ν X =
      ν X - α.1 (subgroupLieAlgebraEquiv S ha X) •
        ν ((subgroupLieAlgebraEquiv S ha).symm (IsKilling.coroot α.1)) := by
  rw [subgroupComplexParameterRepresentation_apply]
  simp [RootPairing.weylGroup.ofIdx, RootPairing.Equiv.reflection_coweightEquiv,
    RootPairing.coreflection_apply]

end SubgroupRoots

end Langlands.RealCoveringGroups
