import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Linear evaluation of a smooth locally finite orbit along compact exponentials -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {K EK HK W V : Type*} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K] [LieGroup IK ∞ K]
  [BoundarylessManifold IK K] [T2Space K]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- Evaluation by a linear map into a normed space carries the compact
orbit differential to the derivative along its actual exponential line.
The evaluated derivative is continuous in the translated group element.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem smoothLocallyFiniteOrbit_linearMap_exp_derivative
    (ρ : Representation ℂ K W) (hρ : IsSmoothLocallyFinite (I := IK) ρ)
    (ℓ : W →ₗ[ℂ] V) (Z : GroupLieAlgebra IK K) (v : W) :
    let γ (t : ℝ) := lieGroupExp (I := IK) (t • Z)
    let D (k : K) := ℓ (smoothLocallyFiniteDifferential hρ Z (ρ k v))
    Continuous D ∧
      ∀ t k, HasDerivAt (fun s : ℝ ↦ ℓ (ρ (γ s * k) v)) (D (γ t * k)) t := by
  intro γ D
  have hγ : ContMDiff 𝓘(ℝ, ℝ) IK ∞ γ := contMDiff_lieGroupExp_smul Z
  have hγ₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hγ' : mfderiv 𝓘(ℝ, ℝ) IK γ 0 (1 : ℝ) = Z := mfderiv_lieGroupExp_smul_zero Z
  have hzero (w : W) :
      HasDerivAt (fun s : ℝ ↦ ℓ (ρ (γ s) w))
        (ℓ (smoothLocallyFiniteDifferential hρ Z w)) 0 := by
    obtain ⟨S, hw, hS, hs⟩ := hρ w
    have hs : IsSmoothFiniteRepresentation (I := IK) hS S.toRepresentation :=
      smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
    let := hS
    let u : S.toSubmodule := ⟨w, hw⟩
    let e := (Module.finBasis ℂ S.toSubmodule).equivFun
    let F := Fin (Module.finrank ℂ S.toSubmodule) → ℂ
    let L : F →L[ℝ] V :=
      (((ℓ.comp S.toSubmodule.subtype).comp e.symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap
    let f (k : K) : F := e (S.toRepresentation k u)
    have hf : ContMDiff IK 𝓘(ℝ, F) ∞ f :=
      (isSmoothFiniteRepresentation_iff_contMDiff hS S.toRepresentation e).mp hs u
    have hchain := mfderiv_comp_apply_of_eq (0 : ℝ)
      (hf.mdifferentiableAt (x := (1 : K)) (by simp))
      (hγ.mdifferentiableAt (x := (0 : ℝ)) (by simp)) hγ₀ (1 : ℝ)
    rw [hγ', mfderiv_eq_fderiv] at hchain
    have hdiff : DifferentiableAt ℝ (f ∘ γ) 0 :=
      ((contMDiff_iff_contDiff.mp (hf.comp hγ)).differentiable (by simp)) 0
    have hdiffMap := hchain.trans (finiteOrbitDerivative_map hS S.toRepresentation e hs u Z).symm
    have hd := (congrArg (fun z : F ↦ HasDerivAt (f ∘ γ) z 0) hdiffMap).mp
      hdiff.hasFDerivAt.hasDerivAt
    have hL := (L.hasFDerivAt.comp (0 : ℝ) hd.hasFDerivAt).hasDerivAt
    have hobs (s : ℝ) : L (f (γ s)) = ℓ (ρ (γ s) w) := by
      change ℓ ((e.symm (e (S.toRepresentation (γ s) u)) : S.toSubmodule) : W) = _
      rw [e.symm_apply_apply]
      rfl
    have hfun : (L : F → V) ∘ (f ∘ γ) = fun s : ℝ ↦ ℓ (ρ (γ s) w) := funext hobs
    rw [hfun] at hL
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] at hL
    change HasDerivAt (fun s : ℝ ↦ ℓ (ρ (γ s) w))
      (ℓ ((e.symm (e (finiteOrbitDerivative hS S.toRepresentation u Z)) : S.toSubmodule) : W)) 0 at hL
    rw [e.symm_apply_apply] at hL
    have hw' := smoothLocallyFiniteDifferential_apply_of_mem hρ S hS hs Z u
    change smoothLocallyFiniteDifferential hρ Z w = _ at hw'
    rw [hw', finiteRepresentationDifferential_apply]
    exact hL
  constructor
  · obtain ⟨S, hv, hS, hs⟩ := hρ v
    have hs : IsSmoothFiniteRepresentation (I := IK) hS S.toRepresentation :=
      smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
    let u : S.toSubmodule := ⟨v, hv⟩
    let J : S.toSubmodule →ₗ[ℂ] V :=
      ℓ.comp (S.toSubmodule.subtype.comp (finiteRepresentationDifferential hS S.toRepresentation hs Z))
    have hJ := (contMDiff_linearMap_finite_orbit hS S.toRepresentation hs J u).continuous
    have hfun : (fun k : K ↦ J (S.toRepresentation k u)) = D := by
      funext k
      change J (S.toRepresentation k u) = ℓ (smoothLocallyFiniteDifferential hρ Z
        (S.toRepresentation k u : W))
      rw [smoothLocallyFiniteDifferential_apply_of_mem hρ S hS hs]
      rfl
    rwa [hfun] at hJ
  · intro t k
    let w := ρ (γ t * k) v
    have h : HasDerivAt (fun s : ℝ ↦ ℓ (ρ (γ s) w))
        (ℓ (smoothLocallyFiniteDifferential hρ Z w)) (t - t) := by
      simpa only [sub_self] using hzero w
    have hshift := h.comp_sub_const t t
    have hfun : (fun s : ℝ ↦ ℓ (ρ (γ (s - t)) w)) =
        fun s : ℝ ↦ ℓ (ρ (γ s * k) v) := by
      funext s
      have hmul : γ (s - t) * γ t = γ s := by
        change lieGroupExp (I := IK) ((s - t) • Z) * lieGroupExp (I := IK) (t • Z) = _
        rw [← lieGroupExp_smul_add, sub_add_cancel]
      simp only [w, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, hmul]
    rw [hfun] at hshift
    exact hshift

end Langlands.RealCoveringGroups
