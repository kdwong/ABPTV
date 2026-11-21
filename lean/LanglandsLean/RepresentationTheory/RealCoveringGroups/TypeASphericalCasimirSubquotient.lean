import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalCasimirOrthogonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebra

/-! # The trace Casimir on the type A spherical subquotient -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false
attribute [local instance] typeACasimirRealEndomorphismAlgebra typeACasimirInducedAddCommGroup

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "E" => (LieGroups.unitsLieAlgebraEquiv (A := M))
local notation "𝔤" => GroupLieAlgebra Iₘ GL

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The actual joint action algebra acts on its modules by the same trace
Casimir scalar as on the spherical principal series.

Blueprint: unitary_shimura.type_a_casimir_induction
-/
theorem typeASphericalCasimir_scalar_jointActionModule (j : J) (lam : J → ℝ) :
    let ν := typeAMatrixParameter lam
    let roots := typeAMatrixPositiveRoots J
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    let P := smoothFiniteCoinducedSubrepresentation Iₘ (K).subtype (B).subtype σ
    let d := differentiatedInducedAction (I := Iₘ) (K).subtype (B).subtype σ
    let A := jointActionAlgebra P.toRepresentation d
    ∀ (W : Type*) [AddCommGroup W] [Module ℂ W] [Module A W] [IsScalarTower ℂ A W],
      let D := jointActionModuleLieHom P.toRepresentation d W
      let X (i k : J) : ℂ ⊗[ℝ] 𝔤 := (1 : ℂ) ⊗ₜ[ℝ] (E).symm (Matrix.single i k 1)
      ∀ w : W, (∑ i, ∑ k, D (X i k) (D (X k i) w)) =
        (↑(∑ i, (lam i ^ 2 - typeAPositiveRootHalfSum i ^ 2)) : ℂ) • w := by
  intro ν roots σ P d A W _ _ _ _ D X w
  let a (i k : J) : A :=
    ⟨d (X i k), Algebra.subset_adjoin (Or.inr ⟨X i k, rfl⟩)⟩
  let z : A := ∑ i, ∑ k, a i k * a k i
  let c : ℂ := ↑(∑ i, (lam i ^ 2 - typeAPositiveRootHalfSum i ^ 2))
  have hscalar : z = algebraMap ℂ A c := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    let F := (jointActionAlgebra P.toRepresentation d).val
    change F z f = c • f
    have he : F z = ∑ i, ∑ k, d (X i k) * d (X k i) := by
      simp only [z, map_sum, map_mul]
      rfl
    rw [he]
    have h := typeASphericalCasimir_scalar_orthogonal j lam f
    simpa only [typeAMatrixCasimir, map_sum, map_mul,
      UniversalEnvelopingAlgebra.lift_ι_apply, typeASphericalMatrixLieAction_apply] using h
  have hD (i k : J) (u : W) : D (X i k) u = a i k • u := rfl
  simp only [hD, ← mul_smul, ← Finset.sum_smul]
  change z • w = c • w
  rw [hscalar, algebraMap_smul]

end Langlands.RealCoveringGroups
