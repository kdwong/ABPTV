import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction

/-!
# The bracket criterion in the compact realization

The inducing Lie action gives the bracket identity at the identity for
two parabolic directions. Together with the mixed bracket identity for
compact directions this suffices, by the tangent sum and compact covariance.

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance parabolicCompactBracketModuleReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X

local instance parabolicCompactBracketScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

variable {E H C K A V P Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [Group C] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieRing A] [LieAlgebra ℂ A] [LieRing P] [LieAlgebra ℂ P]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup V] [Module ℂ V]
  (i : C →* K) (ρ : Representation ℂ C V) (α : Representation ℂ K A)

private abbrev inducedPart := smoothLocallyFinitePart I (coind i ρ)

/-- For the reconstructed operators, the bracket identity on pairs
with one compact tangent vector implies the bracket identity on the
ambient Lie algebra, assuming the tangent sum and the prescribed
parabolic evaluation at the identity.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem parabolicCompactActionOfEvaluation_map_lie_of_mixed
    (D : A →ₗ[ℂ] (inducedPart (I := I) i ρ).toSubmodule →ₗ[ℂ] V)
    (hA : Module.Finite ℂ A) (hα : IsSmoothFiniteRepresentation (I := I) hA α)
    (hD : ∀ c X f, D (α (i c) X) ((inducedPart (I := I) i ρ).toRepresentation (i c) f) =
      ρ c (D X f))
    (hLie : ∀ k X Y, α k ⁅X, Y⁆ = ⁅α k X, α k Y⁆)
    (a : P →ₗ⁅ℂ⁆ A) (b : Q →ₗ[ℂ] A) (d : P →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hSpan : Function.Surjective (a.toLinearMap.coprod b))
    (hP : ∀ p f, D (a p) f = d p (f.val.val 1)) :
    let W := (inducedPart (I := I) i ρ).toSubmodule
    let _ : AddCommGroup W := Submodule.addCommGroup (R := ℂ) (M := coindV i ρ) W
    let T := parabolicCompactActionOfEvaluation i ρ α D hA hα hD
    (∀ q X (f : W), T ⁅b q, X⁆ f = T (b q) (T X f) - T X (T (b q) f)) →
      ∀ X Y (f : W), T ⁅X, Y⁆ f = T X (T Y f) - T Y (T X f) := by
  intro W _ T hMixed
  let π := (inducedPart (I := I) i ρ).toRepresentation
  let ev : W →ₗ[ℂ] V :=
    (LinearMap.proj (1 : K)).comp ((coindV i ρ).subtype.comp
      (inducedPart (I := I) i ρ).toSubmodule.subtype)
  let defect (X Y : A) (f : W) : W :=
    T ⁅X, Y⁆ f - (T X (T Y f) - T Y (T X f))
  have hCov (k : K) (X : A) (f : W) : π k (T X f) = T (α k X) (π k f) :=
    parabolicCompactActionOfEvaluation_covariant i ρ α D hA hα hD k X f
  have hEval (p : P) (f : W) : ev (T (a p) f) = d p (ev f) := by
    change (T (a p) f).val.val 1 = d p (f.val.val 1)
    rw [parabolicCompactActionOfEvaluation_apply, map_one, map_one,
      Module.End.one_apply, Module.End.one_apply]
    exact hP p f
  have hPP (p q : P) (f : W) : ev (defect (a p) (a q) f) = 0 := by
    change ev (T ⁅a p, a q⁆ f - (T (a p) (T (a q) f) - T (a q) (T (a p) f))) = 0
    rw [← a.map_lie, map_sub, map_sub, hEval, hEval, hEval, hEval, hEval, d.map_lie]
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, sub_self]
  have hQ (q : Q) (X : A) (f : W) : defect (b q) X f = 0 := by
    simp only [defect, hMixed, sub_self]
  have hQ' (X : A) (q : Q) (f : W) : defect X (b q) f = 0 := by
    change T ⁅X, b q⁆ f - (T X (T (b q) f) - T (b q) (T X f)) = 0
    rw [← lie_skew X (b q), map_neg, LinearMap.neg_apply, hMixed]
    simp only [neg_sub, sub_self]
  have hAddLeft (X Y Z : A) (f : W) :
      defect (X + Y) Z f = defect X Z f + defect Y Z f := by
    simp only [defect, add_lie, map_add, LinearMap.add_apply]
    abel
  have hAddRight (X Y Z : A) (f : W) :
      defect X (Y + Z) f = defect X Y f + defect X Z f := by
    simp only [defect, lie_add, map_add, LinearMap.add_apply]
    abel
  have hOne (X Y : A) (f : W) : ev (defect X Y f) = 0 := by
    obtain ⟨⟨p, q⟩, hp⟩ := hSpan X
    obtain ⟨⟨p', q'⟩, hp'⟩ := hSpan Y
    change a p + b q = X at hp
    change a p' + b q' = Y at hp'
    rw [← hp, ← hp']
    simp only [hAddLeft, hAddRight, hPP, hQ, hQ', add_zero]
  intro X Y f
  apply sub_eq_zero.mp
  change defect X Y f = 0
  apply Subtype.ext
  apply Subtype.ext
  funext k
  have h : π k (defect X Y f) = defect (α k X) (α k Y) (π k f) := by
    simp only [defect, map_sub, hCov, hLie]
  have hk := congrArg ev h
  rw [hOne] at hk
  change (defect X Y f).val.val (1 * k) = 0 at hk
  change (defect X Y f).val.val k = 0
  simpa only [one_mul] using hk

end Langlands.RealCoveringGroups
