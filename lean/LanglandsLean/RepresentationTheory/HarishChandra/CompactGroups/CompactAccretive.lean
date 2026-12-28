import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDirections
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDensity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # A maximum principle for first-order operators on compact directions -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R J : Type*} [CommRing R] [Algebra ℂ R] [Fintype J]

open Filter Set Topology

variable {L : Type*} [TopologicalSpace L]

variable {r : R →ₐ[ℂ] C(L,ℂ)} {e : L} {D : J → Derivation ℂ R R}

/-- At a maximum of the modulus each real derivative is perpendicular to the value.

Blueprint: harish_chandra.compact_accretive
-/
theorem CompactDirections.maximum (h : CompactDirections r e D) {k : L} {f : R}
    (hk : ∀ a, ‖r f a‖ ≤ ‖r f k‖) (j : J) :
    inner ℝ (r f k) (r (D j f) k) = 0 := by
  obtain ⟨γ,hγ,hg⟩ := h.tangent k j
  have hm : IsLocalMax (fun t ↦ ‖r f (γ t)‖^2) (0 : ℝ) :=
    Eventually.of_forall fun t ↦ by
      change ‖r f (γ t)‖^2 ≤ ‖r f (γ 0)‖^2
      rw [hγ]
      exact pow_le_pow_left₀ (norm_nonneg _) (hk _) _
  have hx := hm.hasDerivAt_eq_zero (hg f).norm_sq
  rw [hγ] at hx
  exact (mul_eq_zero.mp hx).resolve_left (by norm_num)

variable [CompactSpace L]

/-- A scalar term with nonnegative real part and a real vector field give an
accretive operator for the uniform seminorm.

Blueprint: harish_chandra.compact_accretive
-/
theorem CompactDirections.accretive (h : CompactDirections r e D) {b : R} {c : J → R}
    (hb : ∀ k, 0 ≤ (r b k).re) (hc : ∀ k j, (r (c j) k).im = 0)
    (t : ℝ) (ht : 0 ≤ t) (f : R) :
    ‖r f‖ ≤ ‖r (f + (t : ℂ) • regularOperator b (regularField D c) f)‖ := by
  obtain ⟨k,_,hm⟩ := isCompact_univ.exists_isMaxOn ⟨e,Set.mem_univ e⟩
    (r f).continuous.norm.continuousOn
  have hk (x) : ‖r f x‖ ≤ ‖r f k‖ := hm (Set.mem_univ x)
  let T := regularOperator b (regularField D c)
  have hv : 0 ≤ inner ℝ (r f k) (r (T f) k) := by
    change 0 ≤ inner ℝ (r f k) (r (b*f + regularField D c f) k)
    rw [regularField_apply,map_add,ContinuousMap.add_apply,inner_add_right,map_mul,
      ContinuousMap.mul_apply,Complex.inner,mul_assoc,Complex.mul_conj,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    refine add_nonneg (mul_nonneg (hb k) (Complex.normSq_nonneg _)) ?_
    rw [map_sum,ContinuousMap.sum_apply,inner_sum]
    refine Finset.sum_nonneg (fun j _ ↦ ?_)
    rw [map_mul,ContinuousMap.mul_apply,Complex.inner,mul_assoc,Complex.mul_re,hc,zero_mul,
      sub_zero,← Complex.inner,h.maximum hk j,mul_zero]
  refine ((ContinuousMap.norm_le (r f) (norm_nonneg _)).mpr hk).trans
    (le_trans ?_ ((r (f + (t : ℂ) • T f)).norm_coe_le_norm k))
  rw [map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,← Complex.real_smul]
  have hh := mul_nonneg ht hv
  have hh' := norm_add_sq_real (r f k) (t • r (T f) k)
  rw [real_inner_smul_right] at hh'
  nlinarith [norm_nonneg (r f k + t • r (T f) k), sq_nonneg ‖t • r (T f) k‖]

end Langlands.HarishChandra.Jacquet
