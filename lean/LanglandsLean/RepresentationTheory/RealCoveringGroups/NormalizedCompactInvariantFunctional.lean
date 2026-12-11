import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFiniteOrbitAveraging
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The normalized compact-invariant functional on the original carrier

Average an original normalized linear functional along inverse compact
orbits. Original finite-dimensional smooth orbit spaces give scalar
continuity. The compact mean and the original one-dimensional fixed
space give uniqueness on the entire original representation.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [ChartedSpace H K] [AddCommGroup V] [Module ℂ V] [Module ℝ V]
  [IsScalarTower ℝ ℂ V]

private theorem continuous_scalar_orbit_of_smoothLocallyFinite
    (ρ : Representation ℂ K V) (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (l : V →ₗ[ℂ] ℂ) (x : V) : Continuous (fun k : K ↦ l (ρ k x)) := by
  obtain ⟨S, hx, hS, hSs⟩ := hρ x
  have hSs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hSs
  let := hS
  let W := Fin (Module.finrank ℂ S.toSubmodule) → ℂ
  let e : S.toSubmodule ≃ₗ[ℂ] W := (Module.finBasis ℂ S.toSubmodule).equivFun
  let xS : S.toSubmodule := ⟨x, hx⟩
  let lW : W →L[ℂ] ℂ :=
    ((l.comp S.toSubmodule.subtype).comp e.symm.toLinearMap).toContinuousLinearMap
  have hsc := (isSmoothFiniteRepresentation_iff_contMDiff hS S.toRepresentation e).mp hSs
  have hc := lW.continuous.comp (hsc xS).continuous
  have heq : (fun k : K ↦ lW (e (S.toRepresentation k xS))) =
      (fun k : K ↦ l (ρ k x)) := by
    funext k
    change l ((e.symm (e (S.toRepresentation k xS)) : S.toSubmodule) : V) = l (ρ k x)
    rw [e.symm_apply_apply]
    rfl
  change Continuous (fun k : K ↦ lW (e (S.toRepresentation k xS))) at hc
  rwa [heq] at hc

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The original smooth locally finite compact representation with a
one-dimensional fixed space has a unique original invariant linear
functional normalized at a prescribed nonzero original fixed vector.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem existsUnique_normalized_compactInvariant_functional
    (ρ : Representation ℂ K V) (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hdim : Module.finrank ℂ ρ.invariants = 1) (v : ρ.invariants) (hv : v ≠ 0) :
    ∃! l : V →ₗ[ℂ] ℂ, l (v : V) = 1 ∧
      ∀ (k : K) (x : V), l (ρ k x) = l x := by
  classical
  have hvV : (v : V) ≠ 0 := by
    intro hz
    apply hv
    exact Subtype.ext hz
  obtain ⟨l₀, hl₀⟩ := Module.Projective.exists_dual_eq_one ℂ hvV
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
  have hμ : μ Set.univ = 1 := by
    simpa only [μ, PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts K)))
  have hc (x : V) : Continuous (fun k : K ↦ l₀ (ρ k⁻¹ x)) :=
    (continuous_scalar_orbit_of_smoothLocallyFinite ρ hρ l₀ x).comp continuous_inv
  have hi (x : V) : Integrable (fun k : K ↦ l₀ (ρ k⁻¹ x)) μ :=
    (hc x).integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)
  let l : V →ₗ[ℂ] ℂ := {
    toFun := fun x ↦ ∫ k, l₀ (ρ k⁻¹ x) ∂μ
    map_add' := fun x y ↦ by
      change (∫ k, l₀ (ρ k⁻¹ (x + y)) ∂μ) =
        (∫ k, l₀ (ρ k⁻¹ x) ∂μ) + ∫ k, l₀ (ρ k⁻¹ y) ∂μ
      simp only [map_add]
      exact integral_add (hi x) (hi y)
    map_smul' := fun c x ↦ by
      simp only [map_smul, RingHom.id_apply]
      exact integral_smul c (fun k : K ↦ l₀ (ρ k⁻¹ x)) }
  have hlv : l (v : V) = 1 := by
    change (∫ k, l₀ (ρ k⁻¹ (v : V)) ∂μ) = 1
    have hfixed (k : K) : l₀ (ρ k⁻¹ (v : V)) = 1 := by
      rw [v.property k⁻¹, hl₀]
    simp only [hfixed, integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul]
  have hlK (g : K) (x : V) : l (ρ g x) = l x := by
    change (∫ k, l₀ (ρ k⁻¹ (ρ g x)) ∂μ) = ∫ k, l₀ (ρ k⁻¹ x) ∂μ
    have hshift (k : K) :
        l₀ (ρ k⁻¹ (ρ g x)) = l₀ (ρ ((g⁻¹ * k)⁻¹) x) := by
      rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
    simp_rw [hshift]
    exact integral_mul_left_eq_self (fun k : K ↦ l₀ (ρ k⁻¹ x)) g⁻¹
  refine ⟨l, ⟨hlv, hlK⟩, ?_⟩
  intro l' hl'
  apply LinearMap.ext
  intro x
  obtain ⟨a, ha⟩ := exists_compact_fixed_mean_preserving_invariant_functionals ρ hρ x
  obtain ⟨c, hca⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hdim a
  have hcaV : c • (v : V) = (a : V) := congrArg Subtype.val hca
  have hla : l (a : V) = c := by rw [← hcaV, map_smul, hlv, smul_eq_mul, mul_one]
  have hl'a : l' (a : V) = c := by rw [← hcaV, map_smul, hl'.1, smul_eq_mul, mul_one]
  calc
    l' x = l' (a : V) := (ha l' hl'.2).symm
    _ = c := hl'a
    _ = l (a : V) := hla.symm
    _ = l x := ha l hlK


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- A prescribed original scalar functional normalized on the original
fixed vector has a compact-invariant average with the literal Haar
integral formula on the original representation carrier.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compactInvariant_functional_with_haar_formula
    (ρ : Representation ℂ K V) (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (v : ρ.invariants) (l₀ : V →ₗ[ℂ] ℂ) (hl₀ : l₀ (v : V) = 1) :
    let : MeasurableSpace K := borel K
    let : BorelSpace K := ⟨rfl⟩
    let μ : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
    ∃ l : V →ₗ[ℂ] ℂ, l (v : V) = 1 ∧
      (∀ (k : K) (x : V), l (ρ k x) = l x) ∧
      ∀ x : V, l x = ∫ k : K, l₀ (ρ k⁻¹ x) ∂μ := by
  dsimp only
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
  have hμ : μ Set.univ = 1 := by
    simpa only [μ, PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts K)))
  have hc (x : V) : Continuous (fun k : K ↦ l₀ (ρ k⁻¹ x)) :=
    (continuous_scalar_orbit_of_smoothLocallyFinite ρ hρ l₀ x).comp continuous_inv
  have hi (x : V) : Integrable (fun k : K ↦ l₀ (ρ k⁻¹ x)) μ :=
    (hc x).integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)
  let l : V →ₗ[ℂ] ℂ := {
    toFun := fun x ↦ ∫ k, l₀ (ρ k⁻¹ x) ∂μ
    map_add' := fun x y ↦ by
      change (∫ k, l₀ (ρ k⁻¹ (x + y)) ∂μ) =
        (∫ k, l₀ (ρ k⁻¹ x) ∂μ) + ∫ k, l₀ (ρ k⁻¹ y) ∂μ
      simp only [map_add]
      exact integral_add (hi x) (hi y)
    map_smul' := fun c x ↦ by
      simp only [map_smul, RingHom.id_apply]
      exact integral_smul c (fun k : K ↦ l₀ (ρ k⁻¹ x)) }
  have hlv : l (v : V) = 1 := by
    change (∫ k, l₀ (ρ k⁻¹ (v : V)) ∂μ) = 1
    have hfixed (k : K) : l₀ (ρ k⁻¹ (v : V)) = 1 := by
      rw [v.property k⁻¹, hl₀]
    simp only [hfixed, integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul]
  have hlK (g : K) (x : V) : l (ρ g x) = l x := by
    change (∫ k, l₀ (ρ k⁻¹ (ρ g x)) ∂μ) = ∫ k, l₀ (ρ k⁻¹ x) ∂μ
    have hshift (k : K) :
        l₀ (ρ k⁻¹ (ρ g x)) = l₀ (ρ ((g⁻¹ * k)⁻¹) x) := by
      rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
    simp_rw [hshift]
    exact integral_mul_left_eq_self (fun k : K ↦ l₀ (ρ k⁻¹ x)) g⁻¹
  exact ⟨l, hlv, hlK, fun _ ↦ rfl⟩

end Langlands.RealCoveringGroups
