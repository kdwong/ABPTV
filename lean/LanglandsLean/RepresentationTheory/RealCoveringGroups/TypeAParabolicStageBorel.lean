import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicLieGroup
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # The original Borel in the parabolic induction coordinates -/

noncomputable section

open Matrix Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "G" => GL J ℝ
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "B₀" => typeAUpperTriangularSubgroup J
local notation "P[" m "]" => cocharacterMatrixStabilizer (B := ℝ) (m)
local notation "L[" m "]" => typeAParabolicLeviSubgroup (m)
local notation "D[" m "]" => ((B₀).comap (L[m]).subtype)
local notation "S[" m "]" => ((D[m]).comap (typeAParabolicLeviRetraction (m)))
local notation "V" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (id : J → J))
local notation "W" => ↥(LieAlgebra.Orthogonal.so J ℝ).toSubmodule

/-- The Borel inverse image in the parabolic consists of the original
upper triangular matrices, with the original topology.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
def typeAParabolicStageBorelEquiv {m : J → ℤ} (hm : Antitone m) : B₀ ≃ₜ* S[m] := by
  have h (x : P[m]) : x ∈ S[m] ↔ x.val ∈ B₀ := by
    rw [comap_typeAParabolicLeviRetraction_borel_eq hm] <;> rfl
  let f : B₀ → S[m] := fun b ↦
    ⟨Subgroup.inclusion (typeAUpperTriangular_le_parabolic hm) b, (h _).mpr b.property⟩
  let g : S[m] → B₀ := fun b ↦ ⟨b.val.val, (h b.val).mp b.property⟩
  exact { toFun := f
          invFun := g
          left_inv := fun b ↦ Subtype.ext rfl
          right_inv := fun b ↦ Subtype.ext (Subtype.ext rfl)
          map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
          continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
          continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

/-- The stage Borel inherits the original upper triangular atlas.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
@[instance_reducible]
def typeAParabolicStageBorelChartedSpace {m : J → ℤ} (hm : Antitone m) :
    ChartedSpace V S[m] := by
  let _ : ChartedSpace V B₀ := typeAUpperTriangularChartedSpace
  exact localHomeomorphPullbackChartedSpace
    (typeAParabolicStageBorelEquiv hm).symm.toHomeomorph.isLocalHomeomorph

/-- The stage Borel with its transported atlas is a Lie group.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
theorem lieGroup_typeAParabolicStageBorel {m : J → ℤ} (hm : Antitone m) :
    let _ : ChartedSpace V S[m] := typeAParabolicStageBorelChartedSpace hm
    LieGroup 𝓘(ℝ, V) ∞ S[m] := by
  let _ : ChartedSpace V B₀ := typeAUpperTriangularChartedSpace
  let := lieGroup_typeAUpperTriangular (J := J)
  exact localHomeomorphPullback_lieGroup
    (typeAParabolicStageBorelEquiv hm).symm.toMulEquiv.toMonoidHom
    (typeAParabolicStageBorelEquiv hm).symm.toHomeomorph.isLocalHomeomorph

/-- The original ambient factorization is smooth with values in the stage Borel
and the original orthogonal subgroup.

Blueprint: unitary_shimura.type_a_parabolic_lie_group
-/
theorem exists_typeASmoothStageBorelOrthogonalFactors {m : J → ℤ} (hm : Antitone m) (j : J) :
    let _ : ChartedSpace V S[m] := typeAParabolicStageBorelChartedSpace hm
    let _ : ChartedSpace W K := typeAOrthogonalChartedSpace j
    ∃ (b : G → S[m]) (k : G → K),
      ContMDiff 𝓘(ℝ, Matrix J J ℝ) 𝓘(ℝ, V) ∞ b ∧
      ContMDiff 𝓘(ℝ, Matrix J J ℝ) 𝓘(ℝ, W) ∞ k ∧
      ∀ g, (b g).val.val * (k g).val = g := by
  intro _ _
  let _ : ChartedSpace V B₀ := typeAUpperTriangularChartedSpace
  let := lieGroup_typeAUpperTriangular (J := J)
  let := lieGroup_typeAParabolicStageBorel hm
  obtain ⟨b, k, hb, hk, h⟩ := exists_typeASmoothTriangularOrthogonalFactors j
  let e := typeAParabolicStageBorelEquiv hm
  have he : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.toMulEquiv e.continuous
  exact ⟨e ∘ b, k, he.comp hb, hk, h⟩

end Langlands.RealCoveringGroups
