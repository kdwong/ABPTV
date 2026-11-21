import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAUpperTriangularLieGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints

/-! # The sum of the triangular and orthogonal tangent spaces -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "A" => Matrix.blockTriangularSubalgebra ℝ ℝ (id : J → J)
local notation "V" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ))
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iᵦ" => 𝓘(ℝ, ↥A)
local notation "Iₖ" => 𝓘(ℝ, V)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The two original inclusions have surjective sum of their
differentials at the identity.

Blueprint: unitary_shimura.type_a_triangular_orthogonal_tangent
-/
theorem surjective_typeATriangularOrthogonal_tangentSum (j : J) :
    let := typeAUpperTriangularChartedSpace (J := J)
    let := typeAOrthogonalChartedSpace j
    Function.Surjective
      ((mfderiv Iᵦ Iₘ ((B).subtype : B → G) 1).coprod
        (mfderiv Iₖ Iₘ ((K).subtype : K → G) 1)) := by
  intro atlasB atlasK
  let := atlasB
  let := atlasK
  let := lieGroup_typeAUpperTriangular (J := J)
  let := lieGroup_typeAOrthogonal j
  obtain ⟨b, k, hb, hk, hfac⟩ := exists_typeASmoothTriangularOrthogonalFactors j
  let b₀ (g : G) := b g * (b 1)⁻¹
  let k₀ (g : G) := (k 1)⁻¹ * k g
  have hb₀ : ContMDiff Iₘ Iᵦ ∞ b₀ := hb.mul contMDiff_const
  have hk₀ : ContMDiff Iₘ Iₖ ∞ k₀ := contMDiff_const.mul hk
  have hb₁ : b₀ 1 = 1 := mul_inv_cancel _
  have hk₁ : k₀ 1 = 1 := inv_mul_cancel _
  have hcancel : ((b 1 : B) : G)⁻¹ * ((k 1 : K) : G)⁻¹ = 1 := by
    rw [inv_eq_of_mul_eq_one_left (hfac 1), inv_mul_cancel]
  let u : G → G := (B).subtype ∘ b₀
  let v : G → G := (K).subtype ∘ k₀
  have hprod : (fun g ↦ u g * v g) = id := by
    funext g
    change ((b g : G) * (b 1 : G)⁻¹) * ((k 1 : G)⁻¹ * (k g : G)) = g
    rw [mul_assoc, ← mul_assoc ((b 1 : G)⁻¹), hcancel, one_mul, hfac]
  have hB := contMDiff_typeAUpperTriangular_subtype (J := J)
  have hK := contMDiff_typeAOrthogonal_subtype j
  have hu : ContMDiff Iₘ Iₘ ∞ u := hB.comp hb₀
  have hv : ContMDiff Iₘ Iₘ ∞ v := hK.comp hk₀
  have hu₁ : u 1 = 1 := (congrArg (B).subtype hb₁).trans (map_one (B).subtype)
  have hv₁ : v 1 = 1 := (congrArg (K).subtype hk₁).trans (map_one (K).subtype)
  intro X
  refine ⟨⟨mfderiv Iₘ Iᵦ b₀ 1 X, mfderiv Iₘ Iₖ k₀ 1 X⟩, ?_⟩
  have hs := mfderiv_mul_of_eq_one u v hu hv hu₁ hv₁ X
  rw [hprod, mfderiv_id] at hs
  have hdu := mfderiv_comp_apply_of_eq (f := b₀) (g := (B).subtype) (x := (1 : G))
    (hB.mdifferentiableAt (by simp)) (hb₀.mdifferentiableAt (by simp)) hb₁ X
  have hdv := mfderiv_comp_apply_of_eq (f := k₀) (g := (K).subtype) (x := (1 : G))
    (hK.mdifferentiableAt (by simp)) (hk₀.mdifferentiableAt (by simp)) hk₁ X
  change mfderiv Iₘ Iₘ u 1 X = _ at hdu
  change mfderiv Iₘ Iₘ v 1 X = _ at hdv
  rw [hdu, hdv] at hs
  exact hs.symm

end Langlands.RealCoveringGroups
