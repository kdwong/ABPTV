import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieAlgebra
import LieGroups.HomomorphismDifferential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# The actual original rank-one adjoint formulas at every angle

Differentiate the original special-linear matrix inclusion after original
conjugation. The actual tangent identification gives literal matrix
conjugation. The original integrated root homomorphism transports those
identities to the same original normalized root rotation.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold Matrix

namespace Langlands.RealCoveringGroups

local notation "S₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

local instance : NormedAddCommGroup M₂ :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → ℝ))
local instance : NormedSpace ℝ M₂ :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → Fin 2 → ℝ))

local instance originalRankOneAdjointRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The original special-linear tangent identification sends the actual
original group adjoint action to literal matrix conjugation.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem sl2TangentLieEquiv_adjoint_matrix
    (g : S₂) (X : GroupLieAlgebra I₂ S₂) :
    (sl2TangentLieEquiv (LieGroups.lieAdjoint (I := I₂) g X)).val =
      (g : M₂) * (sl2TangentLieEquiv X).val * ((g⁻¹ : S₂) : M₂) := by
  let inc : S₂ → M₂ := fun h ↦ (h : M₂)
  let L : M₂ →L[ℝ] M₂ :=
    ((LinearMap.mulRight ℝ ((g⁻¹ : S₂) : M₂)).comp
      (LinearMap.mulLeft ℝ (g : M₂))).toContinuousLinearMap
  have hi : ContMDiff I₂ 𝓘(ℝ, M₂) ∞ inc := contMDiff_sl2Inclusion
  have hc := LieGroups.contMDiff_conjugation (I := I₂) g
  have heq : inc ∘ (MulAut.conj g : S₂ → S₂) = L ∘ inc := by
    funext h
    rfl
  have hleft := mfderiv_comp_apply_of_eq (1 : S₂)
    (hi.mdifferentiableAt (x := (1 : S₂)) (by simp))
    (hc.mdifferentiableAt (x := (1 : S₂)) (by simp))
    (show MulAut.conj g (1 : S₂) = 1 by simp) X
  have hright := mfderiv_comp_apply (1 : S₂)
    L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (hi.mdifferentiableAt (x := (1 : S₂)) (by simp)) X
  rw [L.hasFDerivAt.hasMFDerivAt.mfderiv] at hright
  change sl2InclusionDifferential (LieGroups.lieAdjoint (I := I₂) g X) =
    L (sl2InclusionDifferential X)
  exact hleft.symm.trans
    ((congrArg (fun q : S₂ → M₂ ↦ mfderiv I₂ 𝓘(ℝ, M₂) q 1 X) heq).trans hright)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The actual original matrix rotation has the full-angle Cartan
adjoint formula in the actual original special-linear tangent Lie algebra.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem sl2Rotation_lieAdjoint_cartan (t : ℝ) :
    sl2TangentLieEquiv (LieGroups.lieAdjoint (I := I₂) (sl2Rotation t)
      (sl2TangentLieEquiv.symm sl2H)) =
      Real.cos (2 * t) • sl2H - (2 * Real.sin (2 * t)) • sl2E +
        Real.sin (2 * t) • sl2CompactGenerator := by
  have hinv : (sl2Rotation t)⁻¹ = sl2Rotation (-t) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← sl2Rotation_add, neg_add_cancel]
    exact sl2Rotation_zero
  apply Subtype.ext
  rw [sl2TangentLieEquiv_adjoint_matrix, sl2TangentLieEquiv.apply_symm_apply, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, sl2H, sl2E, sl2F, sl2CompactGenerator,
      SpecialLinear.val_singleSubSingle, Matrix.single, Matrix.mul_apply,
      Matrix.vecHead, Matrix.vecTail,
      Fin.sum_univ_two, Real.sin_two_mul, Real.cos_two_mul] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The actual original matrix rotation has the full-angle upper-root
adjoint formula in the actual original special-linear tangent Lie algebra.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem sl2Rotation_lieAdjoint_upper (t : ℝ) :
    sl2TangentLieEquiv (LieGroups.lieAdjoint (I := I₂) (sl2Rotation t)
      (sl2TangentLieEquiv.symm sl2E)) =
      (Real.sin (2 * t) / 2) • sl2H + Real.cos (2 * t) • sl2E +
        (Real.sin t) ^ 2 • sl2CompactGenerator := by
  have hinv : (sl2Rotation t)⁻¹ = sl2Rotation (-t) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← sl2Rotation_add, neg_add_cancel]
    exact sl2Rotation_zero
  apply Subtype.ext
  rw [sl2TangentLieEquiv_adjoint_matrix, sl2TangentLieEquiv.apply_symm_apply, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, sl2H, sl2E, sl2F, sl2CompactGenerator,
      SpecialLinear.val_singleSubSingle, Matrix.single, Matrix.mul_apply,
      Matrix.vecHead, Matrix.vecTail,
      Fin.sum_univ_two, Real.sin_two_mul, Real.cos_two_mul] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The same original normalized root rotation satisfies both actual
full-angle adjoint formulas, derived through its actual integrated SL2
homomorphism and actual differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_rootRotation_lieAdjoint_cartan_and_upper
    {EG HG EK HK G K : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IG G] [T2Space G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK)
    [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    (i : K →* G) (hi : ContMDiff IK IG ∞ i)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ r)
    (Φ : S₂ →* G) (hΦ : ContMDiff I₂ IG ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra I₂ S₂,
      mfderiv I₂ IG Φ 1 X = φ (sl2TangentLieEquiv X)) (t : ℝ) :
    LieGroups.lieAdjoint (I := IG) (i (r t)) (φ sl2H) =
        Real.cos (2 * t) • φ sl2H - (2 * Real.sin (2 * t)) • φ sl2E +
          Real.sin (2 * t) • normalizedRootGenerator φ ∧
      LieGroups.lieAdjoint (I := IG) (i (r t)) (φ sl2E) =
        (Real.sin (2 * t) / 2) • φ sl2H + Real.cos (2 * t) • φ sl2E +
          (Real.sin t) ^ 2 • normalizedRootGenerator φ := by
  have hproj : i (r t) = Φ (sl2Rotation t) :=
    congrFun (hr.project_eq_map_sl2Rotation hi Φ hΦ hdΦ) t
  have hnat (Y : SpecialLinear.sl (Fin 2) ℝ) :
      LieGroups.lieAdjoint (I := IG) (Φ (sl2Rotation t)) (φ Y) =
        φ (sl2TangentLieEquiv (LieGroups.lieAdjoint (I := I₂) (sl2Rotation t)
          (sl2TangentLieEquiv.symm Y))) := by
    have h := LieGroups.homLieDifferential_adjoint Φ hΦ
      (sl2Rotation t) (sl2TangentLieEquiv.symm Y)
    change mfderiv I₂ IG Φ 1
        (LieGroups.lieAdjoint (I := I₂) (sl2Rotation t) (sl2TangentLieEquiv.symm Y)) =
      LieGroups.lieAdjoint (I := IG) (Φ (sl2Rotation t))
        (mfderiv I₂ IG Φ 1 (sl2TangentLieEquiv.symm Y)) at h
    rw [hdΦ, hdΦ, sl2TangentLieEquiv.apply_symm_apply] at h
    exact h.symm
  constructor
  · rw [hproj, hnat, sl2Rotation_lieAdjoint_cartan]
    simp only [map_add, map_sub, map_smul, normalizedRootGenerator]
  · rw [hproj, hnat, sl2Rotation_lieAdjoint_upper]
    simp only [map_add, map_smul, normalizedRootGenerator]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3300000 in
/-- An isomorphism on Lie algebras induced by the covering projection
transfers both normalized adjoint formulas to the same lifted rotation.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem covering_rootRotation_lieAdjoint_cartan_and_upper
    {E H EG HG EK HK G G₀ K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
    (I₀ : ModelWithCorners ℝ EG HG)
    [Group G₀] [TopologicalSpace G₀] [ChartedSpace HG G₀] [LieGroup I₀ ∞ G₀]
    [BoundarylessManifold I₀ G₀] [T2Space G₀]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK) [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    (i : K →* G) (hi : ContMDiff IK I ∞ i)
    (q : G →* G₀) (hq : ContMDiff I I₀ ∞ q)
    (e : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I₀ G₀)
    (he : ∀ X, e X = LieGroups.homLieDifferential (I := I) (J := I₀) q X)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I₀ G₀)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := I₀) (IK := IK) (q.comp i) φ r)
    (Φ : RealCoveringGroup.RealSL 2 →* G₀)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I₀ ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I₀ Φ 1 X = φ (sl2TangentLieEquiv X)) :
    let ψ := e.symm.toLieHom.comp φ
    IsNormalizedRootRotation (IG := I) (IK := IK) i ψ r ∧
    ∀ t : ℝ,
      LieGroups.lieAdjoint (I := I) (i (r t)) (ψ sl2H) =
        Real.cos (2 * t) • ψ sl2H - (2 * Real.sin (2 * t)) • ψ sl2E +
          Real.sin (2 * t) • normalizedRootGenerator ψ ∧
      LieGroups.lieAdjoint (I := I) (i (r t)) (ψ sl2E) =
        (Real.sin (2 * t) / 2) • ψ sl2H + Real.cos (2 * t) • ψ sl2E +
          Real.sin t ^ 2 • normalizedRootGenerator ψ := by
  let ψ := e.symm.toLieHom.comp φ
  have hψ (X) : e (ψ X) = φ X := e.apply_symm_apply (φ X)
  have hZ : e (normalizedRootGenerator ψ) = normalizedRootGenerator φ :=
    hψ sl2CompactGenerator
  have hrot : IsNormalizedRootRotation (IG := I) (IK := IK) i ψ r := by
    refine ⟨hr.1, hr.2.1, hr.2.2.1, e.injective ?_⟩
    change e (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ i (r t)) 0 (1 : ℝ)) =
      e (normalizedRootGenerator ψ)
    rw [hZ, he]
    have hc := mfderiv_comp_apply_of_eq (0 : ℝ)
      (hq.mdifferentiableAt (x := (1 : G)) (by simp))
      ((hi.comp hr.1).mdifferentiableAt (x := (0 : ℝ)) (by simp))
      (show i (r 0) = (1 : G) by rw [hr.2.1, map_one]) (1 : ℝ)
    exact hc.symm.trans hr.2.2.2
  refine ⟨hrot, fun t ↦ ?_⟩
  have h := original_rootRotation_lieAdjoint_cartan_and_upper I₀ IK
    (q.comp i) (hq.comp hi) φ r hr Φ hΦ hdΦ t
  have hAd (X : GroupLieAlgebra I G) :
      e (LieGroups.lieAdjoint (I := I) (i (r t)) X) =
        LieGroups.lieAdjoint (I := I₀) ((q.comp i) (r t)) (e X) := by
    rw [he, he X]
    exact LieGroups.homLieDifferential_adjoint q hq (i (r t)) X
  constructor
  · apply e.injective
    change e (LieGroups.lieAdjoint (I := I) (i (r t)) (ψ sl2H)) =
      e (Real.cos (2 * t) • ψ sl2H - (2 * Real.sin (2 * t)) • ψ sl2E +
        Real.sin (2 * t) • normalizedRootGenerator ψ)
    rw [hAd, map_add, map_sub, map_smul, map_smul, map_smul, hψ, hψ, hZ]
    exact h.1
  · apply e.injective
    change e (LieGroups.lieAdjoint (I := I) (i (r t)) (ψ sl2E)) =
      e ((Real.sin (2 * t) / 2) • ψ sl2H + Real.cos (2 * t) • ψ sl2E +
        Real.sin t ^ 2 • normalizedRootGenerator ψ)
    rw [hAd, map_add, map_add, map_smul, map_smul, map_smul, hψ, hψ, hZ]
    exact h.2

end Langlands.RealCoveringGroups
