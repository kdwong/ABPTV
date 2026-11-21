import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Module

/-!
# Finite exponential conjugation

Left and right multiplication commute. The exponential of their
difference is conjugation by the finite exponential of a nilpotent
element. Three such conjugations give the rank-one reflection.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
/-- The finite exponential of a nilpotent inner derivation is conjugation by the finite exponential.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem nilpotent_exp_inner_eq_conjugation
    {A : Type*} [Ring A] [Algebra ℚ A] (a x : A) (ha : IsNilpotent a) :
    let D := LinearMap.mulLeft ℚ a - LinearMap.mulRight ℚ a
    IsNilpotent D ∧ IsNilpotent.exp D x = IsNilpotent.exp a * x * IsNilpotent.exp (-a) := by
  intro D
  let L : A →+* Module.End ℚ A :=
    { toFun := LinearMap.mulLeft ℚ
      map_one' := by ext z; exact one_mul z
      map_mul' := fun u v ↦ LinearMap.ext fun z ↦ mul_assoc u v z
      map_zero' := by ext z; exact zero_mul z
      map_add' := fun u v ↦ LinearMap.ext fun z ↦ add_mul u v z }
  let R : Aᵐᵒᵖ →+* Module.End ℚ A :=
    { toFun := fun u ↦ LinearMap.mulRight ℚ (MulOpposite.unop u)
      map_one' := by ext z; exact mul_one z
      map_mul' := fun u v ↦ LinearMap.ext fun z ↦
        (mul_assoc z (MulOpposite.unop v) (MulOpposite.unop u)).symm
      map_zero' := by ext z; exact mul_zero z
      map_add' := fun u v ↦ LinearMap.ext fun z ↦ mul_add z (MulOpposite.unop u) (MulOpposite.unop v) }
  let r : Aᵐᵒᵖ := MulOpposite.op (-a)
  have hD : D = L a + R r := by
    apply LinearMap.ext
    intro z
    change a * z - z * a = a * z + z * (-a)
    rw [mul_neg, sub_eq_add_neg]
  have hcomm : Commute (L a) (R r) := by
    apply LinearMap.ext
    intro z
    change a * (z * (-a)) = (a * z) * (-a)
    exact (mul_assoc _ _ _).symm
  have hL : IsNilpotent (L a) := ha.map L
  obtain ⟨n, hn⟩ := ha.neg
  have hnR : (R r) ^ n = 0 := by
    rw [← map_pow]
    change R ((MulOpposite.op (-a)) ^ n) = 0
    rw [← MulOpposite.op_pow, hn, MulOpposite.op_zero, map_zero]
  have hR : IsNilpotent (R r) := ⟨n, hnR⟩
  have hExpR : IsNilpotent.exp (R r) x = x * IsNilpotent.exp (-a) := by
    rw [IsNilpotent.exp_eq_sum hnR, IsNilpotent.exp_eq_sum hn, LinearMap.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← map_pow]
    change (k.factorial : ℚ)⁻¹ • (R ((MulOpposite.op (-a)) ^ k)) x =
      x * ((k.factorial : ℚ)⁻¹ • (-a) ^ k)
    rw [← MulOpposite.op_pow, mul_smul_comm]
    rfl
  rw [hD]
  refine ⟨hcomm.isNilpotent_add hL hR, ?_⟩
  rw [IsNilpotent.exp_add_of_commute hcomm hL hR, Module.End.mul_apply,
    ← IsNilpotent.map_exp ha L, hExpR]
  exact (mul_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- When the third inner derivative vanishes, the conjugation formula terminates in degree two.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem nilpotent_exp_conjugation_of_inner_cube_zero
    {A : Type*} [Ring A] [Algebra ℚ A] (a x : A) (ha : IsNilpotent a) :
    let D := LinearMap.mulLeft ℚ a - LinearMap.mulRight ℚ a
    (D ^ 3) x = 0 →
    IsNilpotent.exp a * x * IsNilpotent.exp (-a) = x + D x + (1 / 2 : ℚ) • D (D x) := by
  intro D hx
  obtain ⟨hD, he⟩ := nilpotent_exp_inner_eq_conjugation a x ha
  rw [← he]
  change IsNilpotent.exp D • x = _
  rw [IsNilpotent.exp_smul_eq_sum (show (D ^ 3) • x = 0 from hx) hD]
  norm_num [Finset.sum_range_succ, pow_two, Module.End.mul_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The product of the three simple-root exponentials negates the coroot operator and fixes the common centralizer.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_unit_conjugating_rankOne
    {A : Type*} [Ring A] [Algebra ℚ A] (E F H : A)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (hHE : H * E - E * H = (2 : ℚ) • E)
    (hHF : H * F - F * H = (-2 : ℚ) • F)
    (hEF : E * F - F * E = H) :
    ∃ q : Aˣ, (q : A) * H * (↑q⁻¹ : A) = -H ∧
      ∀ Z : A, Commute E Z → Commute F Z → (q : A) * Z * (↑q⁻¹ : A) = Z := by
  let e : Aˣ := ⟨IsNilpotent.exp E, IsNilpotent.exp (-E),
    IsNilpotent.exp_mul_exp_neg_self hE, IsNilpotent.exp_neg_mul_exp_self hE⟩
  let f : Aˣ := ⟨IsNilpotent.exp (-F), IsNilpotent.exp F,
    IsNilpotent.exp_neg_mul_exp_self hF, IsNilpotent.exp_mul_exp_neg_self hF⟩
  let C (u : Aˣ) : Module.End ℚ A :=
    (LinearMap.mulRight ℚ (↑u⁻¹ : A)).comp (LinearMap.mulLeft ℚ (u : A))
  have hC (u v : Aˣ) (z : A) : C (u * v) z = C u (C v z) := by
    change ((u : A) * (v : A)) * z * ((↑v⁻¹ : A) * (↑u⁻¹ : A)) =
      (u : A) * ((v : A) * z * (↑v⁻¹ : A)) * (↑u⁻¹ : A)
    simp only [mul_assoc]
  let D := LinearMap.mulLeft ℚ E - LinearMap.mulRight ℚ E
  let T := LinearMap.mulLeft ℚ (-F) - LinearMap.mulRight ℚ (-F)
  have hDE : D E = 0 := sub_self _
  have hDH : D H = (-2 : ℚ) • E := by
    change E * H - H * E = _
    rw [← neg_sub, hHE, neg_smul]
  have hTF : T F = 0 := by
    change (-F) * F - F * (-F) = 0
    rw [neg_mul, mul_neg, sub_self]
  have hTH : T H = (-2 : ℚ) • F := by
    change (-F) * H - H * (-F) = _
    calc
      _ = H * F - F * H := by rw [neg_mul, mul_neg]; abel
      _ = _ := hHF
  have hTE : T E = H := by
    change (-F) * E - E * (-F) = H
    rw [← hEF, neg_mul, mul_neg]
    abel
  have hCe (z : A) (hz : (D ^ 3) z = 0) :
      C e z = z + D z + (1 / 2 : ℚ) • D (D z) :=
    nilpotent_exp_conjugation_of_inner_cube_zero E z hE hz
  have hCf (z : A) (hz : (T ^ 3) z = 0) :
      C f z = z + T z + (1 / 2 : ℚ) • T (T z) := by
    change IsNilpotent.exp (-F) * z * IsNilpotent.exp F = _
    simpa only [neg_neg] using nilpotent_exp_conjugation_of_inner_cube_zero (-F) z hF.neg hz
  have heE : C e E = E := by
    have h : (D ^ 3) E = 0 := by
      change D (D (D E)) = 0
      rw [hDE, map_zero, map_zero]
    rw [hCe E h, hDE, map_zero, smul_zero, add_zero, add_zero]
  have heH : C e H = H + (-2 : ℚ) • E := by
    have h : (D ^ 3) H = 0 := by
      change D (D (D H)) = 0
      rw [hDH, map_smul, hDE, smul_zero, map_zero]
    rw [hCe H h, hDH, map_smul, hDE, smul_zero, smul_zero, add_zero]
  have hfH : C f H = H + (-2 : ℚ) • F := by
    have h : (T ^ 3) H = 0 := by
      change T (T (T H)) = 0
      rw [hTH, map_smul, hTF, smul_zero, map_zero]
    rw [hCf H h, hTH, map_smul, hTF, smul_zero, smul_zero, add_zero]
  have hfE : C f E = E + H - F := by
    have h : (T ^ 3) E = 0 := by
      change T (T (T E)) = 0
      rw [hTE, hTH, map_smul, hTF, smul_zero]
    rw [hCf E h, hTE, hTH, smul_smul]
    module
  refine ⟨e * f * e, ?_, ?_⟩
  · change C (e * f * e) H = -H
    rw [hC, hC, heH, map_add, map_smul, hfH, hfE]
    simp only [map_add, map_smul, map_sub, heH, heE]
    module
  · intro Z hEZ hFZ
    have hDz : D Z = 0 := sub_eq_zero.mpr hEZ.eq
    have hTz : T Z = 0 := sub_eq_zero.mpr hFZ.neg_left.eq
    have heZ : C e Z = Z := by
      have h : (D ^ 3) Z = 0 := by
        change D (D (D Z)) = 0
        rw [hDz, map_zero, map_zero]
      rw [hCe Z h, hDz, map_zero, smul_zero, add_zero, add_zero]
    have hfZ : C f Z = Z := by
      have h : (T ^ 3) Z = 0 := by
        change T (T (T Z)) = 0
        rw [hTz, map_zero, map_zero]
      rw [hCf Z h, hTz, map_zero, smul_zero, add_zero, add_zero]
    change C (e * f * e) Z = Z
    rw [hC, hC, heZ, hfZ, heZ]

end Langlands.RealCoveringGroups
