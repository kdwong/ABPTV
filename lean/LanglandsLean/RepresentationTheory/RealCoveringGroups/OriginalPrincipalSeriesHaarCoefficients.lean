import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPrincipalSeriesGlobalFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactInvariantFunctional

/-!
# The original spherical inducing function and its actual Haar coefficient

The same original normalized family and original global factors supply
its one-dimensional fixed space. Original covariance identifies its
fixed function by evaluation at the identity. Averaging that actual
evaluation functional gives the literal integral of the original
inducing function at the original inverse compact element.

`Multiplicative A` denotes the additive original Cartan coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance originalHaarCoefficientRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The original normalized spherical principal series has its unique
fixed inducing function normalized at the identity and an original
invariant functional given by the actual compact Haar integral.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_sphericalPrincipalSeries_vector_and_haar_functional
    {EG EB EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let ρ := P.toRepresentation
    let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let : MeasurableSpace K := borel K
    let : BorelSpace K := ⟨rfl⟩
    let μ : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
    ∃ v : ρ.invariants, v.val.val.val (1 : G) = 1 ∧
      (∀ w : ρ.invariants, w.val.val.val (1 : G) = 1 → w = v) ∧ v ≠ 0 ∧
      ∃ l : P.toSubmodule →ₗ[ℂ] ℂ, l (v : P.toSubmodule) = 1 ∧
        (∀ (u : K) (f : P.toSubmodule), l (ρ u f) = l f) ∧
        (∀ f : P.toSubmodule, l f = ∫ u : K, f.val.val ((u⁻¹ : K) : G) ∂μ) ∧
        IsSmoothLocallyFinite (I := 𝓘(ℝ, EK)) ρ ∧
        Module.finrank ℂ ρ.invariants = 1 ∧
        HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ) ρ d := by
  classical
  dsimp only
  let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
    (Representation.trivial ℂ M ℂ) roots ν
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let : Module ℝ P.toSubmodule := Module.restrictScalars ℝ ℂ P.toSubmodule
  let : IsScalarTower ℝ ℂ P.toSubmodule :=
    IsScalarTower.restrictScalars ℝ ℂ P.toSubmodule
  let ρ := P.toRepresentation
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
  obtain ⟨hρ, hdim, hD⟩ := normalizedPrincipalSeries_spherical_properties_of_global_factors
    B K M hM hsq m logA hm hlog b k hBK hb hk roots ν
  let ev : P.toSubmodule →ₗ[ℂ] ℂ := {
    toFun := fun f ↦ f.val.val (1 : G)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  let e : ρ.invariants →ₗ[ℂ] ℂ := ev.comp ρ.invariants.subtype
  have hezero (w : ρ.invariants) (hw : e w = 0) : w = 0 := by
    have hfixed (u : K) : w.val.val.val (u : G) = w.val.val.val (1 : G) := by
      have h := congrArg (fun f : P.toSubmodule ↦ f.val.val (1 : G)) (w.property u)
      change w.val.val.val ((1 : G) * (u : G)) = w.val.val.val (1 : G) at h
      simpa only [one_mul] using h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change w.val.val.val g = 0
    rw [← hBK g]
    change w.val.val.val (B.subtype (b g) * (k g : G)) = 0
    rw [w.val.val.property (b g) (k g), hfixed (k g),
      show w.val.val.val (1 : G) = 0 from hw, map_zero]
  have hei : Function.Injective e := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hezero
    rw [map_sub, hvw, sub_self]
  let : Nontrivial ρ.invariants :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hdim]; decide)
  obtain ⟨w, hw⟩ := exists_ne (0 : ρ.invariants)
  have hew : e w ≠ 0 := fun hz ↦ hw (hezero w hz)
  let v : ρ.invariants := (e w)⁻¹ • w
  have hev : ev (v : P.toSubmodule) = 1 := by
    change e ((e w)⁻¹ • w) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hew]
  have hv : v ≠ 0 := by
    intro hz
    have h : e v = 1 := hev
    rw [hz, map_zero] at h
    exact zero_ne_one h
  obtain ⟨l, hlv, hlK, hlformula⟩ :=
    exists_compactInvariant_functional_with_haar_formula ρ hρ v ev hev
  have hlpoint (f : P.toSubmodule) :
      l f = ∫ u : K, f.val.val ((u⁻¹ : K) : G) ∂μ := by
    have h := hlformula f
    change l f = ∫ u : K, f.val.val (1 * ((u⁻¹ : K) : G)) ∂μ at h
    simpa only [one_mul] using h
  refine ⟨v, hev, ?_, hv, l, hlv, hlK, hlpoint, hρ, hdim, hD⟩
  intro w hw
  exact hei (hw.trans hev.symm)

end Langlands.RealCoveringGroups
