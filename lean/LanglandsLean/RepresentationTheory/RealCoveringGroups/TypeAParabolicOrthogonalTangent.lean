import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicLieGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactTangentGeometry

/-! # The sum of the matrix parabolic and orthogonal tangent spaces -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "Mat" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "P[" m "]" => cocharacterMatrixStabilizer («B» := ℝ) (m)
local notation "Tₚ[" m "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -(m) i))
local notation "Tᵦ" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (id : J → J))
local notation "Tₖ" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ))
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "Iₖ" => 𝓘(ℝ, Tₖ)
local notation "Iₚ[" m "]" => 𝓘(ℝ, Tₚ[m])

set_option backward.isDefEq.respectTransparency false in
/-- The differential sum for the actual matrix parabolic and orthogonal
subgroups is surjective, by the triangular tangent sum.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
theorem surjective_typeAParabolicOrthogonal_tangentSum
    (o : J) {m : J → ℤ} (hm : Antitone m) :
    let _ : ChartedSpace Tₚ[m] P[m] := typeAParabolicChartedSpace m
    let := typeAOrthogonalChartedSpace o
    Function.Surjective
      ((mfderiv Iₚ[m] Iₘ ((P[m]).subtype : P[m] → G) 1).coprod
        (mfderiv Iₖ Iₘ ((K).subtype : K → G) 1)) := by
  intro _ _
  let := lieGroup_typeAParabolic m
  let := lieGroup_typeAOrthogonal o
  let := typeAUpperTriangularChartedSpace (J := J)
  let := lieGroup_typeAUpperTriangular (J := J)
  exact surjective_parabolicCompactTangentSum_of_le (EG := Mat) (EP := Tₚ[m])
    (EK := Tₖ) (EB := Tᵦ) P[m] K B (typeAUpperTriangular_le_parabolic hm)
    (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m).1
    (surjective_typeATriangularOrthogonal_tangentSum o)

end Langlands.RealCoveringGroups
