import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteOrbitObservation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Sesquilinear pairings along smooth locally finite compact orbits -/

noncomputable section

open Representation
open scoped ContDiff Manifold ComplexConjugate

namespace Langlands.RealCoveringGroups

variable {K EK HK W : Type*} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K] [LieGroup IK ∞ K]
  [BoundarylessManifold IK K] [T2Space K]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- On smooth locally finite orbits, an algebraic sesquilinear form is
continuous and obeys the product rule along compact exponential lines.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem smoothLocallyFiniteOrbit_sesquilinear_exp_derivative
    (ρ : Representation ℂ K W) (hρ : IsSmoothLocallyFinite (I := IK) ρ)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (Z : GroupLieAlgebra IK K) (v w : W) :
    let γ (t : ℝ) := lieGroupExp (I := IK) (t • Z)
    let D (k : K) (x : W) := smoothLocallyFiniteDifferential hρ Z (ρ k x)
    let f (k : K) := b (ρ k v) (ρ k w)
    let df (k : K) := b (D k v) (ρ k w) + b (ρ k v) (D k w)
    Continuous f ∧ Continuous df ∧
      ∀ t k, HasDerivAt (fun s ↦ f (γ s * k)) (df (γ t * k)) t := by
  intro γ D f df
  obtain ⟨S, hvS, hS, hs⟩ := hρ v
  obtain ⟨T, hwT, hT, ht⟩ := hρ w
  have hs : IsSmoothFiniteRepresentation (I := IK) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
  have ht : IsSmoothFiniteRepresentation (I := IK) hT T.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hT T.toRepresentation ht
  obtain ⟨hU, hu⟩ := isSmoothFiniteRepresentation_sup S T hS hT hs ht
  let U := S ⊔ T
  let : Module.Finite ℂ U.toSubmodule := hU
  let ev := (Module.finBasis ℂ U.toSubmodule).equivFun
  let F := Fin (Module.finrank ℂ U.toSubmodule) → ℂ
  let incl : U.toSubmodule →ₗ[ℂ] W := U.toSubmodule.subtype
  obtain ⟨p, hp⟩ := incl.exists_leftInverse_of_injective (by
    exact LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let obs : W →ₗ[ℂ] F := ev.toLinearMap.comp p
  let L : F →ₗ[ℂ] W := incl.comp ev.symm.toLinearMap
  have hL (x : U.toSubmodule) : L (obs (x : W)) = (x : W) := by
    change incl (ev.symm (ev (p (incl x)))) = incl x
    have hx : p (incl x) = x := DFunLike.congr_fun hp x
    rw [ev.symm_apply_apply, hx]
  have hvalues (x : U.toSubmodule) (k : K) :
      L (obs (ρ k (x : W))) = ρ k (x : W) :=
    hL (U.toRepresentation k x)
  have hderivs (x : U.toSubmodule) (k : K) :
      L (obs (D k (x : W))) = D k (x : W) := by
    change L (obs (smoothLocallyFiniteDifferential hρ Z
      (U.toRepresentation k x : W))) =
        smoothLocallyFiniteDifferential hρ Z (U.toRepresentation k x : W)
    rw [smoothLocallyFiniteDifferential_apply_of_mem hρ U hU hu]
    exact hL (finiteRepresentationDifferential hU U.toRepresentation hu Z
      (U.toRepresentation k x))
  let vU : U.toSubmodule := ⟨v, (show S ≤ U from le_sup_left) hvS⟩
  let wU : U.toSubmodule := ⟨w, (show T ≤ U from le_sup_right) hwT⟩
  let B₀ : F →ₗ[ℝ] F →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ (fun x y ↦ b (L x) (L y))
    (fun x y z ↦ by simp only [map_add, LinearMap.add_apply])
    (fun r x y ↦ by
      rw [← algebraMap_smul ℂ r x, map_smul, map_smulₛₗ, LinearMap.smul_apply]
      simp [Complex.real_smul])
    (fun x y z ↦ by simp only [map_add])
    (fun r x y ↦ by
      rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower])
  let B := B₀.toContinuousBilinearMap
  have hB (x y : F) : B x y = b (L x) (L y) := rfl
  have hBc : Continuous (fun p : F × F ↦ B p.1 p.2) :=
    B.isBoundedBilinearMap.continuous
  have hc (x : U.toSubmodule) : Continuous (fun k ↦ obs (ρ k (x : W))) :=
    (contMDiff_linearMap_finite_orbit hU U.toRepresentation hu (obs.comp incl) x).continuous
  have hcv : Continuous (fun k ↦ obs (ρ k v)) := hc vU
  have hcw : Continuous (fun k ↦ obs (ρ k w)) := hc wU
  obtain ⟨hdv, hv⟩ := smoothLocallyFiniteOrbit_linearMap_exp_derivative ρ hρ obs Z v
  obtain ⟨hdw, hw⟩ := smoothLocallyFiniteOrbit_linearMap_exp_derivative ρ hρ obs Z w
  change Continuous (fun k ↦ obs (D k v)) at hdv
  change Continuous (fun k ↦ obs (D k w)) at hdw
  change ∀ t k, HasDerivAt (fun s ↦ obs (ρ (γ s * k) v)) (obs (D (γ t * k) v)) t at hv
  change ∀ t k, HasDerivAt (fun s ↦ obs (ρ (γ s * k) w)) (obs (D (γ t * k) w)) t at hw
  have hfv (k : K) : L (obs (ρ k v)) = ρ k v := hvalues vU k
  have hfw (k : K) : L (obs (ρ k w)) = ρ k w := hvalues wU k
  have hdv' (k : K) : L (obs (D k v)) = D k v := hderivs vU k
  have hdw' (k : K) : L (obs (D k w)) = D k w := hderivs wU k
  constructor
  · simpa only [Function.comp_def, hB, hfv, hfw, f] using
      (hBc.comp (hcv.prodMk hcw))
  constructor
  · have h := (hBc.comp (hdv.prodMk hcw)).add (hBc.comp (hcv.prodMk hdw))
    change Continuous (fun k ↦ B (obs (D k v)) (obs (ρ k w)) +
      B (obs (ρ k v)) (obs (D k w))) at h
    simpa only [hB, hfv, hfw, hdv', hdw', df] using h
  · intro t k
    have h := (B.hasFDerivAt_of_bilinear (hv t k).hasFDerivAt
      (hw t k).hasFDerivAt).hasDerivAt
    simpa only [add_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, hB, hfv, hfw, hdv', hdw', f, df, add_comm] using h

end Langlands.RealCoveringGroups
