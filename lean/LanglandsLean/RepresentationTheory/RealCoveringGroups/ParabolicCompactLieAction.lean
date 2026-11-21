import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactBracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactMixed

/-!
# The ambient Lie algebra action in the compact realization

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance compactLieActionModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance compactLieActionScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {E H K C A P V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [Group C]
  [LieRing A] [LieAlgebra ℂ A] [LieRing P] [LieAlgebra ℂ P] [AddCommGroup V] [Module ℂ V]
  (i : C →* K) (ρ : Representation ℂ C V) (α : Representation ℂ K A)

private abbrev inducedPart := smoothLocallyFinitePart I (coind i ρ)

set_option backward.isDefEq.respectTransparency false in
/-- The compact-realization operators give an ambient Lie algebra action
once the parabolic and compact directions span and the prescribed
evaluation and adjoint differential are compatible with those directions.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem exists_parabolicCompactLieAction_of_evaluation
    (D : A →ₗ[ℂ] (inducedPart (I := I) i ρ).toSubmodule →ₗ[ℂ] V)
    (hA : Module.Finite ℂ A) (hα : IsSmoothFiniteRepresentation (I := I) hA α)
    (hD : ∀ c X f, D (α (i c) X) ((inducedPart (I := I) i ρ).toRepresentation (i c) f) =
      ρ c (D X f))
    (hLie : ∀ k X Y, α k ⁅X, Y⁆ = ⁅α k X, α k Y⁆)
    (a : P →ₗ⁅ℂ⁆ A) (b : (ℂ ⊗[ℝ] GroupLieAlgebra I K) →ₗ[ℂ] A)
    (d : P →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hSpan : Function.Surjective (a.toLinearMap.coprod b))
    (hP : ∀ p f, D (a p) f = d p (f.val.val 1))
    (hb : ∀ k Z, α k (b (1 ⊗ₜ[ℝ] Z)) = b (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) k Z))
    (he : ∀ Z f, D (b (1 ⊗ₜ[ℝ] Z)) f =
      (smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I)
        (coind i ρ)) Z f).val.val 1)
    (ha : ∀ Z X, finiteRepresentationDifferential hA α hα Z X = ⁅b (1 ⊗ₜ[ℝ] Z), X⁆) :
    let W := (inducedPart (I := I) i ρ).toSubmodule
    let _ : AddCommGroup W := Submodule.addCommGroup (R := ℂ) (M := coindV i ρ) W
    let T := parabolicCompactActionOfEvaluation i ρ α D hA hα hD
    ∃ L : A →ₗ⁅ℂ⁆ Module.End ℂ W, L.toLinearMap = T := by
  intro W _ T
  let b₀ := (b.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ (GroupLieAlgebra I K) 1)
  have hReal (Z : GroupLieAlgebra I K) (X : A) (f : W) :
      T ⁅b (1 ⊗ₜ[ℝ] Z), X⁆ f = T (b (1 ⊗ₜ[ℝ] Z)) (T X f) - T X (T (b (1 ⊗ₜ[ℝ] Z)) f) :=
    parabolicCompactActionOfEvaluation_mixed i ρ α D hA hα hD b₀ hb he ha Z X f
  have hComplex (z : ℂ ⊗[ℝ] GroupLieAlgebra I K) (X : A) (f : W) :
      T ⁅b z, X⁆ f = T (b z) (T X f) - T X (T (b z) f) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_lie, LinearMap.zero_apply, sub_self]
    | add z z' hz hz' =>
      simp only [map_add, add_lie, LinearMap.add_apply, hz, hz']
      abel
    | tmul c Z =>
      have h : c ⊗ₜ[ℝ] Z = c • ((1 : ℂ) ⊗ₜ[ℝ] Z) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [h, map_smul, smul_lie, LinearMap.smul_apply, hReal, smul_sub]
  have hFull := parabolicCompactActionOfEvaluation_map_lie_of_mixed
    i ρ α D hA hα hD hLie a b d hSpan hP hComplex
  refine ⟨{ T with map_lie' := ?_ }, rfl⟩
  intro X Y
  apply LinearMap.ext
  intro f
  exact hFull X Y f

end Langlands.RealCoveringGroups
