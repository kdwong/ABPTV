import TauCeti.Algebra.Lie.Sl2.WeightString
import Mathlib.Analysis.Complex.Basic

/-!
# Reflection of weights under locally nilpotent root actions

For a simple-root triple whose two root operators are locally nilpotent,
the set of Cartan weights is invariant under its simple reflection.
The argument uses the finite strings through individual vectors.
-/

noncomputable section

open LieModule

namespace Langlands.RealCoveringGroups

private theorem exists_last_nonzero_linearMap_pow
    {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (v : V)
    (hv : v ≠ 0) (h : ∃ n : ℕ, (T ^ n) v = 0) :
    ∃ m : ℕ, (T ^ (m + 1)) v = 0 ∧ ∀ j ≤ m, (T ^ j) v ≠ 0 := by
  classical
  let n := Nat.find h
  have hn : (T ^ n) v = 0 := Nat.find_spec h
  have hnpos : 0 < n := by
    by_contra! hnon
    have he : n = 0 := Nat.eq_zero_of_le_zero hnon
    rw [he, pow_zero, Module.End.one_apply] at hn
    exact hv hn
  have he : n - 1 + 1 = n := by omega
  refine ⟨n - 1, he.symm ▸ hn, fun j hj ↦ ?_⟩
  exact Nat.find_min h (show j < n by omega)

section LieModule

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V]

private theorem lie_pow_toEnd_of_weight_shift
    (h : LieSubalgebra ℂ g) (X : g) (v : V) (ξ α : h → ℂ)
    (hX : ∀ Y : h, ⁅(Y : g), X⁆ = α Y • X) (hv : ∀ Y : h, ⁅(Y : g), v⁆ = ξ Y • v)
    (n : ℕ) (Y : h) :
    ⁅(Y : g), (toEnd ℂ g V X ^ n) v⁆ = (ξ Y + (n : ℂ) * α Y) • (toEnd ℂ g V X ^ n) v := by
  induction n with
  | zero => simpa only [pow_zero, Module.End.one_apply, Nat.cast_zero, zero_mul, add_zero] using hv Y
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
    rw [leibniz_lie, hX, ih, smul_lie, lie_smul, ← add_smul]
    congr 1
    push_cast
    ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1750000 in
private theorem exists_reflected_weight_of_nonneg
    (h : LieSubalgebra ℂ g) (H : h) (E F : g) (t : IsSl2Triple (H : g) E F)
    (α ξ : Module.Dual ℂ h) (hα : α H = 2)
    (hE : ∀ Y : h, ⁅(Y : g), E⁆ = α Y • E)
    (hF : ∀ Y : h, ⁅(Y : g), F⁆ = (-α Y) • F)
    (hEN : ∀ v : V, ∃ n : ℕ, (toEnd ℂ g V E ^ n) v = 0)
    (hFN : ∀ v : V, ∃ n : ℕ, (toEnd ℂ g V F ^ n) v = 0)
    (v : V) (hv : v ≠ 0) (hξ : ∀ Y : h, ⁅(Y : g), v⁆ = ξ Y • v)
    (hpos : 0 ≤ (ξ H).re) :
    ∃ w : V, w ≠ 0 ∧ ∀ Y : h, ⁅(Y : g), w⁆ = (ξ Y - ξ H * α Y) • w := by
  obtain ⟨k, hk, hkn⟩ := exists_last_nonzero_linearMap_pow _ v hv (hEN v)
  let u := (toEnd ℂ g V E ^ k) v
  have hu : u ≠ 0 := hkn k le_rfl
  have huE : ⁅E, u⁆ = 0 := by
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply] at hk
    exact hk
  have huH (Y : h) : ⁅(Y : g), u⁆ = (ξ Y + (k : ℂ) * α Y) • u :=
    lie_pow_toEnd_of_weight_shift h E v ξ α hE hξ k Y
  let μ := ξ H + (k : ℂ) * 2
  have P : t.HasPrimitiveVectorWith u μ :=
    { ne_zero := hu
      lie_h := by simpa only [hα] using huH H
      lie_e := huE }
  obtain ⟨m, hm, hmn⟩ := exists_last_nonzero_linearMap_pow _ u hu (hFN u)
  have hμ : μ = (m : ℂ) := by
    have he := P.lie_e_pow_succ_toEnd_f m
    rw [hm, lie_zero] at he
    have hc := (smul_eq_zero.mp he.symm).resolve_right (hmn m le_rfl)
    have hm₁ : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hm₁)
  have hkm : k ≤ m := by
    have he := congrArg Complex.re hμ
    simp only [μ, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero] at he
    rw [show (2 : ℂ).re = 2 by norm_num] at he
    have hle : (k : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast hle
  let j := m - k
  have hjm : j ≤ m := Nat.sub_le _ _
  have hcast : (j : ℂ) + (k : ℂ) = (m : ℂ) := by
    exact_mod_cast (Nat.sub_add_cancel hkm)
  have he : (k : ℂ) - (j : ℂ) = -ξ H := by
    dsimp [μ] at hμ
    linear_combination hμ - hcast
  let w := (toEnd ℂ g V F ^ j) u
  refine ⟨w, hmn j hjm, fun Y ↦ ?_⟩
  have hw := lie_pow_toEnd_of_weight_shift h F u
    (fun Y ↦ ξ Y + (k : ℂ) * α Y) (fun Y ↦ -α Y) hF huH j Y
  change ⁅(Y : g), w⁆ = (ξ Y + (k : ℂ) * α Y + (j : ℂ) * (-α Y)) • w at hw
  rw [hw]
  congr 1
  calc
    ξ Y + (k : ℂ) * α Y + (j : ℂ) * (-α Y) = ξ Y + ((k : ℂ) - (j : ℂ)) * α Y := by ring
    _ = ξ Y - ξ H * α Y := by rw [he, neg_mul, sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A weight has a nonzero reflected weight vector when the two
root operators of the simple-root triple are locally nilpotent.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_reflected_weight_of_locallyNilpotent_root_operators
    (h : LieSubalgebra ℂ g) (H : h) (E F : g) (t : IsSl2Triple (H : g) E F)
    (α ξ : Module.Dual ℂ h) (hα : α H = 2)
    (hE : ∀ Y : h, ⁅(Y : g), E⁆ = α Y • E)
    (hF : ∀ Y : h, ⁅(Y : g), F⁆ = (-α Y) • F)
    (hEN : ∀ v : V, ∃ n : ℕ, (toEnd ℂ g V E ^ n) v = 0)
    (hFN : ∀ v : V, ∃ n : ℕ, (toEnd ℂ g V F ^ n) v = 0)
    (v : V) (hv : v ≠ 0) (hξ : ∀ Y : h, ⁅(Y : g), v⁆ = ξ Y • v) :
    ∃ w : V, w ≠ 0 ∧ ∀ Y : h, ⁅(Y : g), w⁆ = (ξ Y - ξ H * α Y) • w := by
  by_cases hp : 0 ≤ (ξ H).re
  · exact exists_reflected_weight_of_nonneg h H E F t α ξ hα hE hF hEN hFN v hv hξ hp
  · have hn : 0 ≤ (ξ (-H)).re := by
      simpa only [map_neg, Complex.neg_re, neg_nonneg] using le_of_lt (lt_of_not_ge hp)
    have hα' : (-α) (-H) = 2 := by
      simpa only [LinearMap.neg_apply, map_neg, neg_neg] using hα
    have hF' (Y : h) : ⁅(Y : g), E⁆ = (-(-α) Y) • E := by
      simpa only [LinearMap.neg_apply, neg_neg] using hE Y
    obtain ⟨w, hw, he⟩ :=
      exists_reflected_weight_of_nonneg h (-H) F E t.symm (-α) ξ hα' hF hF'
        hFN hEN v hv hξ hn
    exact ⟨w, hw, fun Y ↦ by simpa only [map_neg, LinearMap.neg_apply, neg_mul_neg] using he Y⟩

end LieModule

end Langlands.RealCoveringGroups
