import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothInducedCompactAction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth compact-finite convolution through the original finite orbit spaces

The weighted integral takes values in the inducing space. On each
finite-dimensional smooth orbit space its matrix
coefficients give smoothness, and its intertwining map carries finite
orbit spaces to finite orbit spaces. The target left covariance is
explicitly stated; the rank-one theorem derives it from signed original
rotation conjugation.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- A weighted convolution on finite-dimensional inducing values gives
a smooth compact-finite intertwiner when its integral has the target
left covariance. The fixed linear map allows the inducing action to be
identified with its normalizer conjugate.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem exists_smooth_kFinite_compact_weightedConvolution_of_intervalIntegrable
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V] [CompleteSpace V]
    (C D : Subgroup K) (δ : Representation ℂ C V) (σ : Representation ℂ D V)
    (r : ℝ → K) (hr : Continuous r)
    (w : ℝ → ℂ) (a b : ℝ) (hw : IntervalIntegrable w volume a b) (A : V →ₗ[ℂ] V) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) C.subtype δ
    let Q := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) D.subtype σ
    (∀ (f : P.toSubmodule) (m : D) (u : K),
      A (∫ t in a..b, w t • f.val.val (r t * ((m : K) * u))) =
        σ m (A (∫ t in a..b, w t • f.val.val (r t * u)))) →
      ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
        ∀ (f : P.toSubmodule) (u : K),
          (T f).val.val u = A (∫ t in a..b, w t • f.val.val (r t * u)) := by
  classical
  dsimp only
  intro hleft
  let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) C.subtype δ
  let Q := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) D.subtype σ
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let ρ := P.toRepresentation
  have hρ : IsSmoothLocallyFinite (I := I) ρ :=
    isSmoothLocallyFinite_smoothFiniteCoinduced I I (MonoidHom.id K)
      C.subtype δ contMDiff_id
  have hi (f : P.toSubmodule) :
      IntervalIntegrable (fun t : ℝ ↦ w t • f.val.val (r t)) volume a b :=
    hw.smul_continuousOn (f.property.1.continuous.comp hr).continuousOn
  let L : P.toSubmodule →ₗ[ℂ] V := {
    toFun := fun f ↦ ∫ t in a..b, w t • f.val.val (r t)
    map_add' := fun f g ↦ by
      change (∫ t in a..b, w t • (f.val.val (r t) + g.val.val (r t))) = _
      simp_rw [smul_add]
      exact intervalIntegral.integral_add (hi f) (hi g)
    map_smul' := fun c f ↦ by
      change (∫ t in a..b, w t • (c • f.val.val (r t))) =
        c • ∫ t in a..b, w t • f.val.val (r t)
      simp_rw [smul_comm (w _) c]
      exact intervalIntegral.integral_smul c _ }
  let l := A.comp L
  let J : Representation.IntertwiningMap ρ (Representation.coind D.subtype σ) := {
    toLinearMap := {
      toFun := fun f ↦ ⟨fun u ↦ l (ρ u f), fun m u ↦ by
        change A (∫ t in a..b, w t • f.val.val (r t * ((m : K) * u))) =
          σ m (A (∫ t in a..b, w t • f.val.val (r t * u)))
        exact hleft f m u⟩
      map_add' := fun f g ↦ by
        apply Subtype.ext
        funext u
        exact (map_add l (ρ u f) (ρ u g)).trans (by rfl)
      map_smul' := fun c f ↦ by
        apply Subtype.ext
        funext u
        exact (map_smul l c (ρ u f)).trans (by rfl) }
    isIntertwining' u := by
      ext f x
      change l (ρ x (ρ u f)) = l (ρ (x * u) f)
      rw [map_mul, Module.End.mul_apply] }
  have hs (f : P.toSubmodule) : ContMDiff I 𝓘(ℝ, V) ∞ (J f).val := by
    obtain ⟨S, hfS, hS, hSs⟩ := hρ f
    have hSs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
      smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hSs
    let := hS
    let e := (Module.finBasis ℂ S.toSubmodule).equivFun
    let N := Fin (Module.finrank ℂ S.toSubmodule) → ℂ
    let fS : S.toSubmodule := ⟨f, hfS⟩
    let L' : N →L[ℝ] V := LinearMap.toContinuousLinearMap
      (((l.comp S.toSubmodule.subtype).comp e.symm.toLinearMap).restrictScalars ℝ)
    have hsm : ContMDiff I 𝓘(ℝ, N) ∞
        (fun u ↦ e (S.toRepresentation u fS)) :=
      (isSmoothFiniteRepresentation_iff_contMDiff hS S.toRepresentation e).mp hSs fS
    have h := L'.contMDiff.comp hsm
    change ContMDiff I 𝓘(ℝ, V) ∞
      (fun u ↦ l (e.symm (e (S.toRepresentation u fS)) : P.toSubmodule)) at h
    convert h using 1
    funext u
    simp only [LinearEquiv.symm_apply_apply]
    rfl
  have hfin (f : P.toSubmodule) : J f ∈ kFiniteVectors (Representation.coind D.subtype σ) :=
    map_mem_kFiniteVectors J (hρ.isLocallyFinite f)
  let T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation := {
    toLinearMap := {
      toFun := fun f ↦ ⟨J f, ⟨hs f, hfin f⟩⟩
      map_add' := fun f g ↦ Subtype.ext (map_add J f g)
      map_smul' := fun c f ↦ Subtype.ext (map_smul J c f) }
    isIntertwining' u := by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      exact J.isIntertwining ρ _ u f }
  exact ⟨T, fun _ _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The weighted convolution for a continuous scalar kernel.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem exists_smooth_kFinite_compact_weightedConvolution
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V] [CompleteSpace V]
    (C D : Subgroup K) (δ : Representation ℂ C V) (σ : Representation ℂ D V)
    (r : ℝ → K) (hr : Continuous r)
    (w : ℝ → ℂ) (hw : Continuous w) (a b : ℝ) (A : V →ₗ[ℂ] V) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) C.subtype δ
    let Q := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) D.subtype σ
    (∀ (f : P.toSubmodule) (m : D) (u : K),
      A (∫ t in a..b, w t • f.val.val (r t * ((m : K) * u))) =
        σ m (A (∫ t in a..b, w t • f.val.val (r t * u)))) →
      ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
        ∀ (f : P.toSubmodule) (u : K),
          (T f).val.val u = A (∫ t in a..b, w t • f.val.val (r t * u)) := by
  intro P Q hleft
  exact exists_smooth_kFinite_compact_weightedConvolution_of_intervalIntegrable I C D δ σ
    r hr w a b (hw.intervalIntegrable a b) A hleft

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- A scalar compact convolution with the stated original target left
invariance preserves smoothness and compact finiteness, and gives the
actual right-translation intertwiner on the existing induced carriers.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_smooth_kFinite_compact_convolution
    {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    (C D : Subgroup K) (r : ℝ → K) (hr : Continuous r)
    (w : ℝ → ℂ) (hw : Continuous w) (a b : ℝ) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      C.subtype (Representation.trivial ℂ C ℂ)
    let Q := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      D.subtype (Representation.trivial ℂ D ℂ)
    (∀ (f : P.toSubmodule) (m : D) (u : K),
      (∫ t in a..b, w t * f.val.val (r t * ((m : K) * u))) =
        ∫ t in a..b, w t * f.val.val (r t * u)) →
      ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
        ∀ (f : P.toSubmodule) (u : K),
          (T f).val.val u = ∫ t in a..b, w t * f.val.val (r t * u) := by
  intro P Q hleft
  exact exists_smooth_kFinite_compact_weightedConvolution I C D
    (Representation.trivial ℂ C ℂ) (Representation.trivial ℂ D ℂ)
    r hr w hw a b LinearMap.id hleft

end Langlands.RealCoveringGroups
