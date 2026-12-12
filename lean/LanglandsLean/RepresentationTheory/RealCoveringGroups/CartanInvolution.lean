import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieRegularity
import Mathlib.Algebra.Lie.Killing
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Cartan involutions in the real semisimple setting

The form associated to a Lie algebra automorphism is literally
`(X,Y) ↦ -killingForm ℝ L X (ϑ Y)`. Its positive definiteness uses the existing
quadratic-map predicate. The Lie-group condition uses the actual
`GroupLieAlgebra I G` and `mfderiv I I θ 1` of the actual group automorphism.

## Knowledge base

The home node is `unitary_shimura.cartan_involutions`, in
`RepresentationTheory.RealCoveringGroups`. The Cartan predicates retain the
finite-dimensional real semisimple hypotheses. The Killing condition is not
offered as a definition for reductive Lie algebras with nonzero center.

No independent differential or Lie algebra of the group is supplied. Bracket
preservation by the actual differential is not asserted here; consequently no
equivalence of the group and Lie-algebra predicates is claimed. Existence and
compactness theorems and real-points manifold constructions are separate.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

section LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The Killing form with a Lie automorphism in the second argument, multiplied
by minus one.

Blueprint: unitary_shimura.cartan_involutions
-/
def cartanForm (ϑ : L ≃ₗ⁅ℝ⁆ L) : LinearMap.BilinForm ℝ L :=
  -(killingForm ℝ L).compl₂ ϑ.toLinearMap

/-- A Cartan involution of a finite-dimensional real semisimple Lie algebra is
an involutive Lie automorphism with positive definite twisted Killing form.

Blueprint: unitary_shimura.cartan_involutions
-/
def IsCartanInvolution [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) : Prop :=
  Function.Involutive ϑ ∧ (cartanForm ϑ).toQuadraticMap.PosDef

/-- Involutivity and invariance of the Killing form imply symmetry of the
twisted Killing form.

Blueprint: unitary_shimura.cartan_involutions
-/
theorem cartanForm_isSymm (ϑ : L ≃ₗ⁅ℝ⁆ L) (hϑ : Function.Involutive ϑ) :
    (cartanForm ϑ).IsSymm := by
  constructor
  intro x y
  change -killingForm ℝ L x (ϑ y) = -killingForm ℝ L y (ϑ x)
  congr 1
  have h := LieAlgebra.killingForm_of_equiv_apply ϑ y (ϑ x)
  rw [hϑ x] at h
  exact (LieModule.traceForm_comm ℝ L L x (ϑ y)).trans h

end LieAlgebra

section LieGroup

open scoped Manifold ContDiff

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G]

local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) ENat.LEInfty.minSmoothness_le_infty

/-- The Cartan condition for a smooth automorphism of a supplied real Lie group
uses its actual derivative on its actual tangent Lie algebra.

Blueprint: unitary_shimura.cartan_involutions
-/
def IsGroupCartanInvolution [FiniteDimensional ℝ E]
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra I G)]
    (θ : MulAut G) : Prop :=
  ContMDiff I I ∞ θ ∧ Function.Involutive θ ∧
    (LinearMap.BilinMap.toQuadraticMap
      (-(killingForm ℝ (GroupLieAlgebra I G)).compl₂
        (mfderiv I I θ (1 : G)).toLinearMap)).PosDef

omit [CompleteSpace E] [LieGroup I ∞ G] in
/-- The derivative at the identity of an involutive smooth group automorphism
is involutive, by the actual manifold chain rule.

Blueprint: unitary_shimura.cartan_involutions
-/
theorem mfderiv_one_involutive (θ : MulAut G) (hθ : ContMDiff I I ∞ θ)
    (hinv : Function.Involutive θ) :
    Function.Involutive (mfderiv I I θ (1 : G)) := by
  have hcomp : (θ : G → G) ∘ θ = id := funext hinv
  have hd : MDifferentiableAt I I θ (1 : G) :=
    hθ.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp (I' := I) (I'' := I) (1 : G)
    (show MDifferentiableAt I I θ (θ 1) by simpa using hd) hd
  rw [hcomp, mfderiv_id, map_one] at hchain
  intro X
  exact (congrArg (fun f ↦ f X) hchain).symm

end LieGroup

end Langlands.RealCoveringGroups
