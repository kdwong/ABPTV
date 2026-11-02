import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolution

/-!
# The actual differential of a smooth Lie-group automorphism

The home node is `unitary_shimura.lie_group_differential`, in
`RepresentationTheory.RealCoveringGroups`.

The Lie algebra is the existing `GroupLieAlgebra I G`, with Mathlib's bracket
defined by invariant vector fields. The derivative is the actual `mfderiv`
of the actual group automorphism. Smoothness of the inverse is explicit.

## Conversion glossary

The private continuous linear equivalence uses the actual derivatives of the
two inverse maps and the actual chain rule. The private derivative at the
identity regards that same derivative as an endomorphism of the existing
tangent space at the identity, using the equality `θ 1 = 1`. The explicit
bracket type in `mfderiv_mulAut_map_lie` fixes this existing tangent-at-identity
bracket despite the opaque basepoint parameter of Mathlib's tangent-space type.
No new tangent-space or bracket structure is introduced.

The Cartan comparison retains group involutivity: a derivative at the identity
does not detect an automorphism on all components of a disconnected group.
No manifold structure on the real points of an algebraic group is constructed
or independently substituted here.
-/

noncomputable section
open scoped Manifold ContDiff
open VectorField

namespace Langlands.RealCoveringGroups

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G]

local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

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

omit [CompleteSpace E] [LieGroup I ∞ G] in
private theorem inverse_deriv (θ : MulAut G)
    (hθ : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm) (g : G) :
    (mfderiv I I θ g).inverse = mfderiv I I θ.symm (θ g) := by
  exact ContinuousLinearMap.inverse_equiv (derivativeEquiv θ hθ hi g)

private def derivativeOne (θ : MulAut G) : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G :=
  mfderiv I I θ (1 : G)

omit [CompleteSpace E] in
private theorem invariant_naturality (θ : MulAut G)
    (hθ : ContMDiff I I ∞ θ) (g : G) (v : GroupLieAlgebra I G) :
    mfderiv I I θ g (mulInvariantVectorField v g) =
      mulInvariantVectorField (derivativeOne θ v) (θ g) := by
  have heq : (θ : G → G) ∘ (g * ·) = ((θ g) * ·) ∘ θ :=
    funext (fun x ↦ θ.map_mul g x)
  have h := mfderiv_comp (I' := I) (I'' := I) (1 : G)
    (hθ.mdifferentiableAt (by simp))
    ((contMDiff_mul_left (n := ∞) (a := g)).mdifferentiableAt (by simp))
  rw [heq,
    mfderiv_comp (I' := I) (I'' := I) (1 : G)
    ((contMDiff_mul_left (n := ∞) (a := θ g)).mdifferentiableAt (by simp))
    (hθ.mdifferentiableAt (by simp))] at h
  rw [mul_one, θ.map_one] at h
  exact congrArg (fun f ↦ f v) h.symm

omit [CompleteSpace E] in
private theorem pullback_invariant (θ : MulAut G)
    (hθ : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (v : GroupLieAlgebra I G) :
    mpullback I I θ (mulInvariantVectorField (derivativeOne θ v)) =
      mulInvariantVectorField v := by
  funext g
  rw [mpullback_apply, ← invariant_naturality θ hθ g v, inverse_deriv θ hθ hi g]
  exact congrArg (fun f ↦ f (mulInvariantVectorField v g)) (symm_deriv_comp θ hθ hi g)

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
  have h := mpullback_mlieBracket
    (mdifferentiableAt_mulInvariantVectorField (derivativeOne θ v))
    (mdifferentiableAt_mulInvariantVectorField (derivativeOne θ w))
    (hθ.contMDiffAt (x := (1 : G))) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  rw [pullback_invariant θ hθ hi, pullback_invariant θ hθ hi] at h
  simp only [mpullback_apply] at h
  rw [θ.map_one] at h
  let D := derivativeOne (I := I) θ
  change D.inverse ⁅D v, D w⁆ = ⁅v, w⁆ at h
  change (mfderiv I I θ (1 : G)).inverse (⁅D v, D w⁆ : GroupLieAlgebra I G) = ⁅v, w⁆ at h
  rw [inverse_deriv θ hθ hi, map_one] at h
  have h' := congrArg D h
  have hc := symm_deriv_comp θ.symm hi hθ (1 : G)
  rw [MulEquiv.symm_symm, θ.symm.map_one] at hc
  have hh := congrArg (fun f ↦ f ⁅D v, D w⁆) hc
  exact h'.symm.trans hh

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

/-- The group Cartan condition is equivalent to group involutivity and the
Cartan condition for the actual derivative. Group involutivity is retained
even when the group is disconnected.

Blueprint: unitary_shimura.lie_group_differential
-/
theorem isGroupCartanInvolution_iff [FiniteDimensional ℝ E]
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra I G)]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm) :
    IsGroupCartanInvolution (I := I) θ ↔
      Function.Involutive θ ∧
        IsCartanInvolution (mulAutDifferential θ hθ hi) := by
  constructor
  · rintro ⟨_, hinv, hpos⟩
    refine ⟨hinv, ?_, ?_⟩
    · intro v
      exact mfderiv_one_involutive θ hθ hinv v
    · exact hpos
  · rintro ⟨hinv, hD⟩
    exact ⟨hθ, hinv, hD.2⟩

end Langlands.RealCoveringGroups
