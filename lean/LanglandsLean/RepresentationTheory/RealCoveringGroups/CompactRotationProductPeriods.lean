import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2DiagonalDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothOneParameterSubgroups
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Periods of products of compact root rotations

If a product of rank-one rotations is the identity, commutation with the
other diagonal curves tests each rotation separately in its original
rank-one subgroup.
-/

noncomputable section

open scoped ContDiff Manifold Matrix

namespace Langlands.RealCoveringGroups

local notation "S" => RealCoveringGroup.RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- The positive diagonal matrices form a one-parameter subgroup.

Blueprint: unitary_shimura.compact_rotation_product_periods
-/
theorem sl2Diagonal_parameter_add (s t : ℝ) :
    sl2Diagonal (s + t) = sl2Diagonal s * sl2Diagonal t := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diagonal, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.diag2_coe', Real.exp_add, mul_comm]

private theorem sin_eq_zero_of_commute_sl2Diagonal (t : ℝ)
    (h : Commute (sl2Rotation t) (sl2Diagonal 1)) : Real.sin t = 0 := by
  have hentry := congrArg (fun x : S ↦ (x : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h.eq
  change ((↑(sl2Rotation t * sl2Diagonal 1) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) =
    ((↑(sl2Diagonal 1 * sl2Rotation t) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) at hentry
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hentry
  have he : Real.sin t * Real.exp (-1) = Real.exp 1 * Real.sin t := by
    simpa [sl2Rotation, sl2Diagonal, Matrix.SpecialLinearGroup.diag2_coe',
      Matrix.mul_apply, Fin.sum_univ_two, Real.exp_neg] using hentry
  have hne : Real.exp 1 - Real.exp (-1) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_exp.mpr (by norm_num)))
  have hz : Real.sin t * (Real.exp 1 - Real.exp (-1)) = 0 := by
    rw [mul_sub, mul_comm (Real.sin t) (Real.exp 1), ← he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_right hne

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G]

/-- If the image of a rank-one rotation centralizes the positive diagonal
curve and the rank-one differential is injective, its parameter is an
integer multiple of pi.

Blueprint: unitary_shimura.compact_rotation_product_periods
-/
theorem exists_int_mul_pi_of_rankOne_rotation_commutes_diagonal
    (Φ : S →* G) (hΦ : ContMDiff IS I ∞ Φ)
    (hΦinj : Function.Injective (mfderiv IS I Φ (1 : S))) (t : ℝ)
    (hcomm : ∀ s, Commute (Φ (sl2Rotation t)) (Φ (sl2Diagonal s))) :
    ∃ n : ℤ, (n : ℝ) * Real.pi = t := by
  let r := sl2Rotation t
  let c : ℝ → S := MulAut.conj r ∘ sl2Diagonal
  have hc : ContMDiff IR IS ∞ c := by
    change ContMDiff IR IS ∞ (fun s ↦ r * sl2Diagonal s * r⁻¹)
    exact (contMDiff_const.mul contMDiff_sl2Diagonal).mul contMDiff_const
  have hc₀ : c 0 = 1 := by simp [c]
  have hcm (s u : ℝ) : c (s + u) = c s * c u := by
    change MulAut.conj r (sl2Diagonal (s + u)) =
      MulAut.conj r (sl2Diagonal s) * MulAut.conj r (sl2Diagonal u)
    rw [sl2Diagonal_parameter_add, map_mul]
  have hΦc : (Φ : S → G) ∘ c = (Φ : S → G) ∘ sl2Diagonal := by
    funext s
    change Φ (r * sl2Diagonal s * r⁻¹) = Φ (sl2Diagonal s)
    rw [map_mul, map_mul, map_inv, (hcomm s).eq, mul_inv_cancel_right]
  have hd₁ := mfderiv_comp_apply_of_eq (0 : ℝ) (hΦ.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) hc₀ (1 : ℝ)
  have hd₂ := mfderiv_comp_apply_of_eq (0 : ℝ) (hΦ.mdifferentiableAt (by simp))
    (contMDiff_sl2Diagonal.mdifferentiableAt (by simp)) sl2Diagonal_zero (1 : ℝ)
  have hd : mfderiv IR IS c 0 (1 : ℝ) = mfderiv IR IS sl2Diagonal 0 (1 : ℝ) := by
    apply hΦinj
    exact hd₁.symm.trans ((congrArg (fun f : ℝ → G ↦ mfderiv IR I f 0 (1 : ℝ)) hΦc).trans hd₂)
  have h := smooth_oneParameter_eq_of_mfderiv_eq hc contMDiff_sl2Diagonal hc₀ sl2Diagonal_zero
    hcm sl2Diagonal_parameter_add hd
  have h₁ : r * sl2Diagonal 1 * r⁻¹ = sl2Diagonal 1 := congrFun h 1
  exact Real.sin_eq_zero_iff.mp
    (sin_eq_zero_of_commute_sl2Diagonal t (mul_inv_eq_iff_eq_mul.mp h₁))

private theorem commute_of_list_prod_commute {ι D : Type*} [Group D] (f : ι → D)
    (d : D) (i : ι) (l : List ι) (hn : l.Nodup) (hi : i ∈ l)
    (hother : ∀ j ∈ l, j ≠ i → Commute (f j) d)
    (hprod : Commute (l.map f).prod d) : Commute (f i) d := by
  classical
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    change Commute (f j * (l.map f).prod) d at hprod
    by_cases hji : j = i
    · subst j
      have htail : Commute (l.map f).prod d := Commute.list_prod_left _ _ (by
        intro x hx
        obtain ⟨j, hjl, rfl⟩ := List.mem_map.mp hx
        exact hother j (List.mem_cons_of_mem _ hjl) (fun he ↦ hj (he ▸ hjl)))
      simpa only [mul_inv_cancel_right] using hprod.mul_left htail.inv_left
    · have hhead := hother j (List.mem_cons_self) hji
      have hit : i ∈ l := (List.mem_cons.mp hi).resolve_left (fun hij ↦ hji hij.symm)
      apply ih hl hit (fun k hk ↦ hother k (List.mem_cons_of_mem _ hk))
      simpa only [inv_mul_cancel_left] using hhead.inv_left.mul_left hprod

/-- For pairwise distinct factors, commutation with the other diagonal
curves forces every parameter in a product projecting to the identity
to be an integer multiple of pi.

Blueprint: unitary_shimura.compact_rotation_product_periods
-/
theorem exists_int_mul_pi_of_rankOne_rotation_product_eq_one {ι : Type*}
    (Φ : ι → S →* G) (hΦ : ∀ i, ContMDiff IS I ∞ (Φ i))
    (hΦinj : ∀ i, Function.Injective (mfderiv IS I (Φ i) (1 : S)))
    (l : List ι) (hn : l.Nodup) (t : ι → ℝ)
    (hcomm : ∀ i ∈ l, ∀ j ∈ l, j ≠ i → ∀ s,
      Commute (Φ j (sl2Rotation (t j))) (Φ i (sl2Diagonal s)))
    (hprod : (l.map fun j ↦ Φ j (sl2Rotation (t j))).prod = 1) :
    ∀ i ∈ l, ∃ n : ℤ, (n : ℝ) * Real.pi = t i := by
  intro i hi
  apply exists_int_mul_pi_of_rankOne_rotation_commutes_diagonal (Φ i) (hΦ i) (hΦinj i)
  intro s
  apply commute_of_list_prod_commute _ _ i l hn hi (fun j hj hji ↦ hcomm i hi j hj hji s)
  rw [hprod]
  exact Commute.one_left _

/-- If the projected product centralizes each of the positive diagonal
curves, then the product of the lifted rotations lies in the subgroup
generated by their endpoints at pi.

Blueprint: unitary_shimura.compact_rotation_product_periods
-/
theorem rankOne_rotation_product_mem_endpointSubgroup_of_map_commutes_diagonal
    {ι D : Type*} [Group D]
    (p : D →* G) (Φ : ι → S →* G) (hΦ : ∀ i, ContMDiff IS I ∞ (Φ i))
    (hΦinj : ∀ i, Function.Injective (mfderiv IS I (Φ i) (1 : S)))
    (r : ι → Multiplicative ℝ →* D)
    (hr : ∀ i s, p (r i (Multiplicative.ofAdd s)) = Φ i (sl2Rotation s))
    (l : List ι) (hn : l.Nodup) (t : ι → ℝ)
    (hcomm : ∀ i ∈ l, ∀ j ∈ l, j ≠ i → ∀ s,
      Commute (Φ j (sl2Rotation (t j))) (Φ i (sl2Diagonal s)))
    (hprod : ∀ i ∈ l, ∀ s, Commute (p (l.map fun j ↦ r j (Multiplicative.ofAdd (t j))).prod)
      (Φ i (sl2Diagonal s))) :
    (l.map fun j ↦ r j (Multiplicative.ofAdd (t j))).prod ∈
      Subgroup.closure (Set.range fun j ↦ r j (Multiplicative.ofAdd Real.pi)) := by
  have hbase : p (l.map fun j ↦ r j (Multiplicative.ofAdd (t j))).prod =
      (l.map fun j ↦ Φ j (sl2Rotation (t j))).prod := by
    have he : (p : D → G) ∘ (fun j ↦ r j (Multiplicative.ofAdd (t j))) =
        fun j ↦ Φ j (sl2Rotation (t j)) := funext fun j ↦ hr j (t j)
    rw [map_list_prod, List.map_map, he]
  have hparam (i : ι) (hi : i ∈ l) : ∃ n : ℤ, (n : ℝ) * Real.pi = t i := by
    apply exists_int_mul_pi_of_rankOne_rotation_commutes_diagonal (Φ i) (hΦ i) (hΦinj i)
    intro s
    exact commute_of_list_prod_commute _ _ i l hn hi (fun j hj hji ↦ hcomm i hi j hj hji s)
      (hbase ▸ hprod i hi s)
  let P := Subgroup.closure (Set.range fun j ↦ r j (Multiplicative.ofAdd Real.pi))
  apply P.list_prod_mem
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  obtain ⟨n, hn⟩ := hparam i hi
  rw [← hn, ← zsmul_eq_mul, ofAdd_zsmul, map_zpow]
  exact P.zpow_mem (Subgroup.subset_closure ⟨i, rfl⟩) n

/-- A product of lifted rotations with trivial projection lies in the
subgroup generated by their endpoints at pi.

Blueprint: unitary_shimura.compact_rotation_product_periods
-/
theorem rankOne_rotation_product_mem_endpointSubgroup_of_map_eq_one {ι D : Type*} [Group D]
    (p : D →* G) (Φ : ι → S →* G) (hΦ : ∀ i, ContMDiff IS I ∞ (Φ i))
    (hΦinj : ∀ i, Function.Injective (mfderiv IS I (Φ i) (1 : S)))
    (r : ι → Multiplicative ℝ →* D)
    (hr : ∀ i s, p (r i (Multiplicative.ofAdd s)) = Φ i (sl2Rotation s))
    (l : List ι) (hn : l.Nodup) (t : ι → ℝ)
    (hcomm : ∀ i ∈ l, ∀ j ∈ l, j ≠ i → ∀ s,
      Commute (Φ j (sl2Rotation (t j))) (Φ i (sl2Diagonal s)))
    (hprod : p (l.map fun j ↦ r j (Multiplicative.ofAdd (t j))).prod = 1) :
    (l.map fun j ↦ r j (Multiplicative.ofAdd (t j))).prod ∈
      Subgroup.closure (Set.range fun j ↦ r j (Multiplicative.ofAdd Real.pi)) :=
  rankOne_rotation_product_mem_endpointSubgroup_of_map_commutes_diagonal p Φ hΦ hΦinj r hr l hn t
    hcomm (fun i _ s ↦ hprod.symm ▸ Commute.one_left (Φ i (sl2Diagonal s)))

end Langlands.RealCoveringGroups
