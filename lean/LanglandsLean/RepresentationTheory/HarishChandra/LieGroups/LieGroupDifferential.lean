import LieGroups.HomomorphismLieAlgebra
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanInvolution
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieRegularity

/-! # Differentials of Lie group automorphisms

The derivative at the identity of an involution is involutive by the chain
rule. For a smooth automorphism with smooth inverse, preservation of the
bracket identifies this derivative with a Lie algebra automorphism.
-/

noncomputable section
open scoped Manifold ContDiff
open VectorField

namespace Langlands.RealCoveringGroups

/-- The tangent Lie algebra is finite-dimensional when the space of local coordinates is finite-dimensional. -/
local instance finiteDimensionalGroupLieAlgebra
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G]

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

omit [CompleteSpace E] [LieGroup I ∞ G] in
private theorem symm_deriv_comp (θ : MulAut G)
    (hθ : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm) (g : G) :
    (mfderiv I I θ.symm (θ g)).comp (mfderiv I I θ g) = .id ℝ _ := by
  have hcomp : (θ.symm : G → G) ∘ θ = id := funext θ.symm_apply_apply
  have h := mfderiv_comp (I' := I) (I'' := I) g
    (hi.mdifferentiableAt (by simp)) (hθ.mdifferentiableAt (by simp))
  rw [hcomp, mfderiv_id] at h
  exact h.symm

private def derivativeEquiv (θ : MulAut G)
    (hθ : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm) (g : G) :
    TangentSpace I g ≃L[ℝ] TangentSpace I (θ g) :=
  { mfderiv I I θ g with
    invFun := mfderiv I I θ.symm (θ g)
    continuous_toFun := (mfderiv I I θ g).continuous
    continuous_invFun := (mfderiv I I θ.symm (θ g)).continuous
    left_inv := fun v ↦ congrArg (fun f ↦ f v) (symm_deriv_comp θ hθ hi g)
    right_inv := fun v ↦ by
      have h := symm_deriv_comp θ.symm hi hθ (θ g)
      rw [MulEquiv.symm_symm, θ.symm_apply_apply] at h
      exact congrArg (fun f ↦ f v) h }

/-- The actual derivative at the identity preserves the existing tangent Lie
bracket when the given group automorphism and its inverse are smooth.

Blueprint: unitary_shimura.lie_group_differential
-/
theorem mfderiv_mulAut_map_lie (θ : MulAut G)
    (hθ : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (v w : GroupLieAlgebra I G) :
    mfderiv I I θ (1 : G) ⁅v, w⁆ =
      @Bracket.bracket (GroupLieAlgebra I G) (GroupLieAlgebra I G) inferInstance
        (mfderiv I I θ (1 : G) v) (mfderiv I I θ (1 : G) w) := by
  exact LieGroups.homLieDifferential_map_lie θ.toMonoidHom hθ v w

/-- The actual derivative of a smooth group automorphism with smooth inverse,
as an equivalence of the existing tangent Lie algebra.

Blueprint: unitary_shimura.lie_group_differential
-/
def mulAutDifferential (θ : MulAut G)
    (hθ : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm) :
    GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G :=
  { (derivativeEquiv θ hθ hi (1 : G)).toLinearEquiv with
    map_lie' := fun {v w} ↦ mfderiv_mulAut_map_lie θ hθ hi v w }

/-- The Lie algebra equivalence evaluates by the actual manifold derivative.

Blueprint: unitary_shimura.lie_group_differential
-/
@[simp] theorem mulAutDifferential_apply (θ : MulAut G)
    (hθ : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (v : GroupLieAlgebra I G) :
    mulAutDifferential θ hθ hi v = mfderiv I I θ (1 : G) v := rfl

end Langlands.RealCoveringGroups
