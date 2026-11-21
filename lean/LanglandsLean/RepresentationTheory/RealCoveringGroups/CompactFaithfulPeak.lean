import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFiniteInvariantInnerProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactScalarMatrixCoefficients
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A scalar coefficient with strict maximum on a faithful compact realization -/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold ComplexConjugate

namespace Langlands.RealCoveringGroups

local instance (priority := 25) compactPeakModuleReal
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) compactPeakScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

variable {K E H V : Type*} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H K] [LieGroup I ∞ K]

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary dual of a smooth finite-dimensional representation
is smooth.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem isSmoothFiniteRepresentation_dual_of_lieGroup
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (hV : Module.Finite ℂ V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    ∃ hD : Module.Finite ℂ (Module.Dual ℂ V),
      IsSmoothFiniteRepresentation (I := I) hD ρ.dual := by
  let : Module.Finite ℂ V := hV
  let b := Module.finBasis ℂ V
  let hD : Module.Finite ℂ (Module.Dual ℂ V) := Module.Finite.of_basis b.dualBasis
  refine ⟨hD, (isSmoothFiniteRepresentation_iff_contMDiff hD ρ.dual b.dualBasis.equivFun).mpr ?_⟩
  intro ℓ
  apply contMDiff_pi_space.mpr
  intro j
  have he (k : K) : b.dualBasis.equivFun (ρ.dual k ℓ) j = ℓ (ρ k⁻¹ (b j)) := by
    rw [Module.Basis.dualBasis_equivFun]
    rfl
  simp_rw [he]
  exact (contMDiff_linearMap_finite_orbit hV ρ hρ ℓ (b j)).comp
    (contMDiff_inv (I := I) (n := ∞))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The normalized real trace of a nonzero faithful unitary
representation gives a smooth locally finite scalar function in
\([0,1]\) with its strict maximum at the identity.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_smoothCompactScalar_peak_of_faithful_unitary
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ V) ρ)
    (hfaith : Function.Injective ρ)
    (hU : ∀ k v w, inner ℂ (ρ k v) (ρ k w) = inner ℂ v w) :
    ∃ q : K → ℝ, Continuous q ∧ (∀ k, 0 ≤ q k) ∧ q 1 = 1 ∧
      (∀ k ≠ 1, q k < 1) ∧
      trivialCoinducedScalar (fun k ↦ (q k : ℂ)) ∈
        smoothLocallyFinitePart I (coind (1 : PUnit.{1} →* K) (Representation.trivial ℂ PUnit.{1} ℂ)) := by
  let d := Module.finrank ℂ V
  have hd : 0 < d := Module.finrank_pos
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let e := stdOrthonormalBasis ℂ V
  let a (j : Fin d) (k : K) := inner ℂ (e j) (ρ k (e j))
  let a' (j : Fin d) (k : K) := inner ℂ (e j) (ρ k⁻¹ (e j))
  let q (k : K) := (1 / 2 : ℝ) + (∑ j, (a j k).re) / (2 * d)
  have hn (k : K) (x : V) : ‖ρ k x‖ = ‖x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (ρ k x), hU, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have haC (j : Fin d) : Continuous (a j) :=
    (contMDiff_linearMap_finite_orbit inferInstance ρ hρ ((innerSL ℂ (e j)).toLinearMap) (e j)).continuous
  have hqC : Continuous q := by
    exact continuous_const.add ((continuous_finsetSum _ fun j _ ↦
      Complex.continuous_re.comp (haC j)).div_const _)
  have hbounds (j : Fin d) (k : K) : -1 ≤ (a j k).re ∧ (a j k).re ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (e j) (ρ k (e j))
    rw [hn, e.norm_eq_one, one_mul] at h
    have h' := (Complex.abs_re_le_norm (a j k)).trans h
    exact abs_le.mp h'
  have hq₀ (k : K) : 0 ≤ q k := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d)))
      (fun j _ ↦ (hbounds j k).1)
    have hsum : -(d : ℝ) ≤ ∑ j, (a j k).re := by simpa using h
    have hdiv : -(1 / 2 : ℝ) ≤ (∑ j, (a j k).re) / (2 * d) :=
      (le_div_iff₀ (mul_pos (by norm_num) hdR)).mpr (by nlinarith)
    dsimp only [q]
    linarith
  have ha₁ (j : Fin d) : (a j 1).re = 1 := by
    change RCLike.re (inner ℂ (e j) (ρ 1 (e j))) = 1
    rw [map_one, Module.End.one_apply, ← norm_sq_eq_re_inner, e.norm_eq_one, one_pow]
  have hq₁ : q 1 = 1 := by
    simp only [q, ha₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [ne_of_gt hdR]
    ring
  have hstrict (k : K) (hk : k ≠ 1) : q k < 1 := by
    have hmoved : ∃ j : Fin d, ρ k (e j) ≠ e j := by
      by_contra! he
      apply hk (hfaith ?_)
      apply e.toBasis.ext
      intro j
      change ρ k (e j) = ρ 1 (e j)
      rw [map_one, Module.End.one_apply]
      exact he (show Fin d from j)
    obtain ⟨j, hj⟩ := hmoved
    have hj₀ : (a j k).re < 1 := by
      have hs := norm_sub_sq (𝕜 := ℂ) (ρ k (e j)) (e j)
      rw [hn, e.norm_eq_one, inner_re_symm] at hs
      have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hj))
      change (RCLike.re (inner ℂ (e j) (ρ k (e j)))) < 1
      linarith
    have hsum : (∑ j, (a j k).re) < (d : ℝ) := by
      have h := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin d)))
        (fun j _ ↦ (hbounds j k).2) ⟨j, Finset.mem_univ _, hj₀⟩
      simpa using h
    have hdiv : (∑ j, (a j k).re) / (2 * d) < 1 / 2 :=
      (div_lt_iff₀ (mul_pos (by norm_num) hdR)).mpr (by nlinarith)
    dsimp only [q]
    linarith
  refine ⟨q, hqC, hq₀, hq₁, hstrict, ?_⟩
  let T := smoothLocallyFinitePart I (coind (1 : PUnit.{1} →* K)
    (Representation.trivial ℂ PUnit.{1} ℂ))
  have ha (j : Fin d) : trivialCoinducedScalar (a j) ∈ T :=
    matrixCoefficient_mem_smoothLocallyFinitePart_trivialCoinduced ρ inferInstance hρ
      ((innerSL ℂ (e j)).toLinearMap) (e j)
  obtain ⟨hD, hDs⟩ := isSmoothFiniteRepresentation_dual_of_lieGroup ρ inferInstance hρ
  have ha' (j : Fin d) : trivialCoinducedScalar (a' j) ∈ T :=
    matrixCoefficient_mem_smoothLocallyFinitePart_trivialCoinduced ρ.dual hD hDs
      (Module.Dual.eval ℂ V (e j)) ((innerSL ℂ (e j)).toLinearMap)
  have hconj (j : Fin d) (k : K) : a' j k = conj (a j k) := by
    have hk : ρ k (ρ k⁻¹ (e j)) = e j := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    change inner ℂ (e j) (ρ k⁻¹ (e j)) = conj (inner ℂ (e j) (ρ k (e j)))
    rw [← hU k (e j) (ρ k⁻¹ (e j)), hk, inner_conj_symm]
  have hreal (j : Fin d) (k : K) : ((a j k).re : ℂ) = (a j k + a' j k) / 2 := by
    rw [hconj]
    apply Complex.ext <;> simp
  have h1 : trivialCoinducedScalar (1 : K → ℂ) ∈ T := by
    simpa only [pow_zero] using
      (pow_mem_smoothLocallyFinitePart_trivialCoinduced (ha ⟨0, hd⟩) 0)
  let L : (K → ℂ) →ₗ[ℂ] (coindV (1 : PUnit.{1} →* K)
      (Representation.trivial ℂ PUnit.{1} ℂ)) :=
    { toFun := trivialCoinducedScalar
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heq : (fun k ↦ (q k : ℂ)) =
      (1 / 2 : ℂ) • (1 : K → ℂ) + (1 / (4 * d) : ℂ) • ∑ j, (a j + a' j) := by
    funext k
    simp only [q, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Pi.add_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, Finset.sum_apply, mul_one, hreal, ← Finset.sum_div]
    field_simp [hdC]
    ring
  change L (fun k ↦ (q k : ℂ)) ∈ T.toSubmodule
  rw [heq, map_add, map_smul, map_smul, map_sum]
  exact T.toSubmodule.add_mem (T.toSubmodule.smul_mem _ h1) (T.toSubmodule.smul_mem _
    (T.toSubmodule.sum_mem fun j _ ↦ by
      rw [map_add]
      exact T.toSubmodule.add_mem (ha j) (ha' j)))

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero faithful smooth finite-dimensional representation of a
compact group supplies a smooth locally finite scalar function with
strict maximum at the identity.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_smoothCompactScalar_peak_of_faithful
    {K E H V : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H K] [LieGroup I ∞ K]
    [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulRightInvariant μ]
    (ρ : Representation ℂ K V) (hV : Module.Finite ℂ V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hfaith : Function.Injective ρ) :
    ∃ q : K → ℝ, Continuous q ∧ (∀ k, 0 ≤ q k) ∧ q 1 = 1 ∧
      (∀ k ≠ 1, q k < 1) ∧
      trivialCoinducedScalar (fun k ↦ (q k : ℂ)) ∈
        smoothLocallyFinitePart I (coind (1 : PUnit.{1} →* K) (Representation.trivial ℂ PUnit.{1} ℂ)) := by
  let : Module.Finite ℂ V := hV
  obtain ⟨p, hp⟩ := exists_invariantInnerProduct_of_smoothFinite_compact μ ρ hV hρ
  let : InnerProductSpace.Core ℂ V := p
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  exact exists_smoothCompactScalar_peak_of_faithful_unitary ρ hρ hfaith hp

end Langlands.RealCoveringGroups
