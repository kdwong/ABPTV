import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointVariation
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Differentiation of the compact projection of the adjoint action -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance parabolicAdjointDerivativeRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H G F J K B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IG : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace J] {IK : ModelWithCorners ℝ F J}
  [Group K] [TopologicalSpace K] [ChartedSpace J K] [LieGroup IK ∞ K]
  [BoundarylessManifold IK K] [T2Space K]
  [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A scalar coordinate of the compactly translated adjoint vector is
continuous, and its derivative along left translation is the same
coordinate of the bracket with the compact generator.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem compactAdjoint_linearMap_exp_derivative
    (r : G →* Bˣ) (hr : ContMDiff IG 𝓘(ℝ, B) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := IG) (J := 𝓘(ℝ, B)) r))
    (j : K →* G) (hj : ContMDiff IK IG ∞ j) (ℓ : E →L[ℝ] ℝ)
    (X : GroupLieAlgebra IG G) (Z : GroupLieAlgebra IK K) :
    let γ (t : ℝ) := lieGroupExp (I := IK) (t • Z)
    let z := LieGroups.homLieDifferential (I := IK) (J := IG) j Z
    let Y (k : K) := LieGroups.lieAdjoint (I := IG) (j k) X
    let a (k : K) := ℓ (Y k)
    let D (k : K) := ℓ (⁅z, Y k⁆ : GroupLieAlgebra IG G)
    Continuous a ∧ Continuous D ∧
      ∀ t k, HasDerivAt (fun s : ℝ ↦ a (γ s * k)) (D (γ t * k)) t := by
  intro γ z Y a D
  obtain ⟨hc, hd⟩ := continuous_lieAdjoint_and_hasDerivAt_of_injective_differential r hr hri
  have hY : Continuous (fun k : K ↦ (Y k : E)) := (hc X).comp hj.continuous
  let L : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] E from LieAlgebra.ad ℝ (GroupLieAlgebra IG G) z)
  have hD : Continuous D := by
    change Continuous (fun k : K ↦ ℓ (L (Y k)))
    exact ℓ.continuous.comp (L.continuous.comp hY)
  refine ⟨ℓ.continuous.comp hY, hD, ?_⟩
  intro t k
  let y := Y (γ t * k)
  let f (s : ℝ) := ℓ (LieGroups.lieAdjoint (I := IG) (lieGroupExp (I := IG) (s • z)) y)
  have h0 : HasDerivAt f (D (γ t * k)) 0 :=
    ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd z y)
  have ht : HasDerivAt f (D (γ t * k)) (t - t) := by
    simpa only [sub_self] using h0
  have hs := ht.comp_sub_const t t
  have hexp (s : ℝ) : j (γ s) = lieGroupExp (I := IG) (s • z) := by
    change j (lieGroupExp (I := IK) (s • Z)) = _
    rw [lieGroupExp_naturality j hj]
    change lieGroupExp (I := IG)
      (LieGroups.homLieDifferential (I := IK) (J := IG) j (s • Z)) = _
    rw [map_smul]
  have hfun : (fun s : ℝ ↦ f (s - t)) = fun s : ℝ ↦ a (γ s * k) := by
    funext s
    have hmul : γ (s - t) * γ t = γ s := by
      change lieGroupExp (I := IK) ((s - t) • Z) * lieGroupExp (I := IK) (t • Z) = _
      rw [← lieGroupExp_smul_add, sub_add_cancel]
    calc
      _ = a (γ (s - t) * (γ t * k)) := by
        change f (s - t) = ℓ (LieGroups.lieAdjoint (I := IG) (j (γ (s - t) * (γ t * k))) X)
        rw [map_mul, LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply, hexp]
      _ = _ := by rw [← mul_assoc, hmul]
  rwa [hfun] at hs

end Langlands.RealCoveringGroups
