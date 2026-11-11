import TauCeti.Algebra.Lie.Sl2.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Module

/-!
# The two-pi identity for finite-dimensional rank-one representations

The home node is `unitary_shimura.sl2_compact_generator_period`, in
`RepresentationTheory.RealCoveringGroups`. This is the standard linear
representation argument underlying the integration paragraph following
ABPTV (4.3), p. 710; it is not a separately numbered ABPTV lemma.

TauCeti's general integer eigenspace theorem is reused, including its
classification and rank-one complete-reducibility proofs checked against
Lean 4.33. The two-pi identity below assumes neither irreducibility nor
diagonalizability nor a period. The zero-generator case is included.

## Conversion glossary

The matrices H,E,F,J are the existing original real matrix Lie algebra
elements. The representation has values in the existing complex linear
endomorphisms, regarded as a real Lie algebra by canonical restriction of
scalars. `LinearMap.toContinuousLinearMap` is the existing finite-dimensional
conversion of the same endomorphism; its underlying linear map is unchanged.
The exponential is the existing `NormedSpace.exp` on continuous endomorphisms.
The rotated triple lies in that same complex endomorphism algebra, acting
on the original V by Mathlib's standard evaluation action.

This lemma supplies the endomorphism period needed for descent. Applying
it through an actual faithful smooth representation of the original group
and the algebraic coroot comparison remain separate obligations.
-/

noncomputable section
open scoped Topology
namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing


/-- Rotating three elements satisfying the rank-one relations gives a complex sl2 triple whose diagonal element is minus i times the compact generator.

Blueprint: unitary_shimura.sl2_compact_generator_period
-/
theorem isSl2Triple_rotated_compact {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (h e f : L) (hef : ⁅e, f⁆ = h)
    (hhe : ⁅h, e⁆ = (2 : ℂ) • e) (hhf : ⁅h, f⁆ = -((2 : ℂ) • f))
    (hj : e - f ≠ 0) :
    IsSl2Triple ((-Complex.I) • (e - f))
      ((2 : ℂ)⁻¹ • (h + Complex.I • (e + f)))
      ((2 : ℂ)⁻¹ • (h - Complex.I • (e + f))) := by
  have heh : ⁅e, h⁆ = -((2 : ℂ) • e) := by rw [← lie_skew, hhe]
  have hfh : ⁅f, h⁆ = (2 : ℂ) • f := by rw [← lie_skew, hhf, neg_neg]
  have hfe : ⁅f, e⁆ = -h := by rw [← lie_skew, hef]
  constructor
  · exact smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hj
  · simp only [smul_lie, lie_smul, add_lie, lie_add, lie_sub,
      lie_self, hef, hhe, hhf, heh, hfh, hfe]
    norm_num [smul_smul]
    module
  · simp only [smul_lie, lie_smul, lie_add, sub_lie,
      lie_self, hef, heh, hfh, hfe, two_smul]
    norm_num [smul_smul]
    module
  · simp only [smul_lie, lie_smul, lie_add, sub_lie, lie_sub,
      lie_self, hef, heh, hfh, hfe, two_smul]
    norm_num [smul_smul]
    module


section AnalyticAux

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The actual continuous-endomorphism exponential acts on an eigenvector by the scalar exponential.

Blueprint: unitary_shimura.sl2_compact_generator_period
-/
theorem exp_apply_of_eigenvector (A : V →L[ℂ] V) (z : ℂ) (v : V)
    (hv : A v = z • v) :
    NormedSpace.exp A v = Complex.exp z • v := by
  have hpow (n : ℕ) : (A ^ n) v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul]
      rw [pow_succ]
  have hs := (ContinuousLinearMap.apply ℂ V v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  have ht := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  simp only [FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.apply_apply, hpow, smul_smul] at hs
  have he := hs.unique ht
  simpa only [← Complex.exp_eq_exp_ℂ] using he

/-- If minus i times an endomorphism is spanned by its integer eigenspaces, its exponential at two pi is the identity.

Blueprint: unitary_shimura.sl2_compact_generator_period
-/
theorem exp_two_pi_eq_one_of_integer_eigenspaces (A : V →L[ℂ] V)
    (hspan : (⨆ n : ℤ, Module.End.eigenspace ((-Complex.I) • A.toLinearMap) (n : ℂ)) = ⊤) :
    NormedSpace.exp ((2 * Real.pi : ℂ) • A) = 1 := by
  have heig (n : ℤ) (v : V)
      (hv : v ∈ Module.End.eigenspace ((-Complex.I) • A.toLinearMap) (n : ℂ)) :
      NormedSpace.exp ((2 * Real.pi : ℂ) • A) v = v := by
    rw [Module.End.mem_eigenspace_iff] at hv
    have hvA : A v = (Complex.I * n) • v := by
      have ht := congrArg (fun w : V => Complex.I • w) hv
      simpa only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using ht
    have hvB : ((2 * Real.pi : ℂ) • A) v =
        ((2 * Real.pi : ℂ) * (Complex.I * n)) • v := by
      simp only [smul_apply, hvA, smul_smul]
    rw [exp_apply_of_eigenvector _ _ _ hvB]
    have hz : Complex.exp ((2 * Real.pi : ℂ) * (Complex.I * n)) = 1 := by
      apply Complex.exp_eq_one_iff.mpr
      exact ⟨n, by ring⟩
    rw [hz, one_smul]
  have hk : (⨆ n : ℤ, Module.End.eigenspace ((-Complex.I) • A.toLinearMap) (n : ℂ)) ≤
      LinearMap.ker ((NormedSpace.exp ((2 * Real.pi : ℂ) • A)).toLinearMap - LinearMap.id) := by
    refine iSup_le fun n v hv => ?_
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      LinearMap.id_apply, sub_eq_zero] using heig n v hv
  rw [hspan, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hk
  ext v
  exact LinearMap.congr_fun hk v

end AnalyticAux

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Three complex endomorphisms satisfying the rank-one relations have the two-pi identity for their compact generator, without any spectral or period hypothesis.

Blueprint: unitary_shimura.sl2_compact_generator_period
-/
theorem exp_two_pi_sub_eq_one (h e f : Module.End ℂ V)
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = (2 : ℂ) • e)
    (hhf : ⁅h, f⁆ = -((2 : ℂ) • f)) :
    NormedSpace.exp ((2 * Real.pi : ℂ) • LinearMap.toContinuousLinearMap (e - f)) = 1 := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  by_cases hj : e - f = 0
  · simp [hj]
  have ht := isSl2Triple_rotated_compact h e f hef hhe hhf hj
  apply exp_two_pi_eq_one_of_integer_eigenspaces
  have hs := TauCeti.iSup_eigenspace_toEnd_intCast_eq_top
    (K := ℂ) (L := Module.End ℂ V) (M := V) ht
  change (⨆ n : ℤ, Module.End.eigenspace ((-Complex.I) • (e - f)) (n : ℂ)) = ⊤
  change (⨆ n : ℤ, Module.End.eigenspace ((-Complex.I) • (e - f)) (n : ℂ)) = ⊤ at hs
  exact hs

/-- Every finite-dimensional complex representation of the original real matrix sl2 has the two-pi exponential identity for the existing compact generator.

Blueprint: unitary_shimura.sl2_compact_generator_period
-/
theorem exp_two_pi_sl2_compactGenerator
    (ρ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Module.End ℂ V) :
    NormedSpace.exp ((2 * Real.pi : ℂ) •
      LinearMap.toContinuousLinearMap (ρ sl2CompactGenerator)) = 1 := by
  have hef : ⁅ρ sl2E, ρ sl2F⁆ = ρ sl2H := by
    rw [← ρ.map_lie, sl2_isSl2Triple.lie_e_f]
  have hhe : ⁅ρ sl2H, ρ sl2E⁆ = (2 : ℂ) • ρ sl2E := by
    rw [← ρ.map_lie, sl2_isSl2Triple.lie_h_e_nsmul, map_nsmul]
    simp only [two_smul]
  have hhf : ⁅ρ sl2H, ρ sl2F⁆ = -((2 : ℂ) • ρ sl2F) := by
    rw [← ρ.map_lie, sl2_isSl2Triple.lie_h_f_nsmul, map_neg, map_nsmul]
    simp only [two_smul]
  simpa only [sl2CompactGenerator, map_sub] using
    exp_two_pi_sub_eq_one (ρ sl2H) (ρ sl2E) (ρ sl2F) hef hhe hhf

end Langlands.RealCoveringGroups
