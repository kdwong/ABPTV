import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-! # The scalar kernel of twisted Clifford conjugation -/

noncomputable section

open CliffordAlgebra Module QuadraticMap

namespace Langlands.ClassicalAndExceptionalGroups

section Field

variable {k : Type*} [Field k] [CharZero k] {M : Type*} [AddCommGroup M] [Module k M]

local instance cliffordTwistedCenterTwoInvertible : Invertible (2 : k) :=
  invertibleOfNonzero (by norm_num)

private theorem clifford_twisted_commutator_eq_contract
    (Q : QuadraticForm k M) (v : M) (x : CliffordAlgebra Q) :
    ι Q v * x - involute x * ι Q v =
      (2 : k) • contractLeft (associated (R := k) Q v) x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [involute.commutes, (Algebra.commutes c (ι Q v)).symm, sub_self,
      contractLeft_algebraMap, smul_zero]
  | add x y hx hy =>
    simp only [mul_add, map_add, add_mul, smul_add]
    rw [← hx, ← hy]
    abel
  | ι_mul x w hx =>
    have hp : (2 : k) * associated (R := k) Q v w = polar Q v w := by
      have h := congrArg (fun L : LinearMap.BilinForm k M ↦ L v w)
        (two_nsmul_associated k Q)
      simpa only [two_nsmul, LinearMap.add_apply, two_mul, polarBilin_apply_apply] using h
    rw [contractLeft_ι_mul, smul_sub, smul_smul, hp, ← mul_smul_comm, ← hx,
      Algebra.smul_def, map_mul, involute_ι, neg_mul, neg_mul, sub_neg_eq_add]
    rw [← mul_assoc, ι_mul_ι_comm v w]
    noncomm_ring

section Exterior

variable {I : Type*} [DecidableEq I] (b : Basis I k M)

local notation "Q₀" => (0 : QuadraticForm k M)
local notation "A" => CliffordAlgebra (0 : QuadraticForm k M)

private def eraseExteriorCoordinate (i : I) : Module.End k A :=
  LinearMap.id - (LinearMap.mulLeft k (ι Q₀ (b i))).comp (contractLeft (b.coord i))

omit [CharZero k] [DecidableEq I] in
private theorem eraseExteriorCoordinate_apply (i : I) (x : A) :
    eraseExteriorCoordinate b i x = x - ι Q₀ (b i) * contractLeft (b.coord i) x :=
  rfl

omit [CharZero k] [DecidableEq I] in
private theorem eraseExteriorCoordinate_mul_self (i : I) (x : A) :
    eraseExteriorCoordinate b i (ι Q₀ (b i) * x) = 0 := by
  rw [eraseExteriorCoordinate_apply, contractLeft_ι_mul]
  simp [mul_sub, ← mul_assoc, ι_sq_scalar]

omit [CharZero k] [DecidableEq I] in
private theorem eraseExteriorCoordinate_mul_other (i j : I) (h : i ≠ j) (x : A) :
    eraseExteriorCoordinate b i (ι Q₀ (b j) * x) =
      ι Q₀ (b j) * eraseExteriorCoordinate b i x := by
  have hc : b.coord i (b j) = 0 := by simp [h]
  have ha : ι Q₀ (b i) * ι Q₀ (b j) = -(ι Q₀ (b j) * ι Q₀ (b i)) := by
    rw [ι_mul_ι_comm]
    simp [polar]
  rw [eraseExteriorCoordinate_apply, eraseExteriorCoordinate_apply, contractLeft_ι_mul,
    hc, zero_smul, zero_sub, mul_neg, sub_neg_eq_add, ← mul_assoc, ha, neg_mul,
    ← sub_eq_add_neg, mul_sub, mul_assoc]

private def eraseExteriorCoordinates : List I → Module.End k A
  | [] => LinearMap.id
  | i :: l => (eraseExteriorCoordinate b i).comp (eraseExteriorCoordinates l)

private theorem eraseExteriorCoordinates_mul (l : List I) (j : I) (x : A) :
    eraseExteriorCoordinates b l (ι Q₀ (b j) * x) =
      if j ∈ l then 0 else ι Q₀ (b j) * eraseExteriorCoordinates b l x := by
  induction l with
  | nil => simp [eraseExteriorCoordinates]
  | cons i l ih =>
    simp only [eraseExteriorCoordinates, LinearMap.comp_apply, ih]
    by_cases hj : j ∈ l
    · simp [hj]
    · by_cases hji : j = i
      · subst j
        simp [hj, eraseExteriorCoordinate_mul_self]
      · simp [hj, hji, eraseExteriorCoordinate_mul_other b i j (Ne.symm hji)]

private theorem exists_scalar_of_exterior_contractLeft_eq_zero [Fintype I]
    (l : List I) (hl : ∀ i : I, i ∈ l) (x : A)
    (hx : ∀ i, contractLeft (b.coord i) x = 0) :
    ∃ c : k, x = algebraMap k A c := by
  have hfix (l' : List I) : eraseExteriorCoordinates b l' x = x := by
    induction l' with
    | nil => rfl
    | cons i l' ih =>
      simp [eraseExteriorCoordinates, ih, eraseExteriorCoordinate_apply, hx]
  have hscalar (c : k) (l' : List I) :
      eraseExteriorCoordinates b l' (algebraMap k A c) = algebraMap k A c := by
    induction l' with
    | nil => rfl
    | cons i l' ih =>
      simp [eraseExteriorCoordinates, ih, eraseExteriorCoordinate_apply, contractLeft_algebraMap]
  have himage (y : A) : ∃ c : k, eraseExteriorCoordinates b l y = algebraMap k A c := by
    induction y using CliffordAlgebra.left_induction with
    | algebraMap c => exact ⟨c, hscalar c l⟩
    | add y z hy hz =>
      obtain ⟨c, hc⟩ := hy
      obtain ⟨d, hd⟩ := hz
      exact ⟨c + d, by rw [map_add, hc, hd, map_add]⟩
    | ι_mul y v _ =>
      refine ⟨0, ?_⟩
      have hv := b.sum_repr v
      rw [← hv, map_sum, Finset.sum_mul, map_sum]
      simp only [map_smul, smul_mul_assoc, eraseExteriorCoordinates_mul, if_pos (hl _),
        smul_zero, Finset.sum_const_zero, map_zero]
  obtain ⟨c, hc⟩ := himage x
  exact ⟨c, (hfix l).symm.trans hc⟩

end Exterior

/-- The twisted centralizer of the vector subspace of a nondegenerate
finite-dimensional Clifford algebra over a field of characteristic zero consists of scalars.

Blueprint: classical_and_exceptional_groups.clifford_twisted_center
-/
theorem exists_scalar_of_clifford_twisted_commutes_over_field [FiniteDimensional k M]
    (Q : QuadraticForm k M) (hQ : Q.Nondegenerate) (x : CliffordAlgebra Q)
    (hx : ∀ v, ι Q v * x = involute x * ι Q v) :
    ∃ c : k, x = algebraMap k (CliffordAlgebra Q) c := by
  let B := associated (R := k) Q
  have hn : B.Nondegenerate := nondegenerate_associated_iff.mpr hQ
  have hBi : Function.Injective B :=
    LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hn.1)
  have hBs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := k) (V := M)).symm).mp hBi
  let b := Module.finBasis k M
  let e := equivExterior Q
  have hc (i : Fin (Module.finrank k M)) :
      contractLeft (b.coord i) (e x) = 0 := by
    obtain ⟨v, hv⟩ := hBs (b.coord i)
    have h := clifford_twisted_commutator_eq_contract Q v x
    rw [hx v, sub_self] at h
    have hzero : contractLeft (B v) x = 0 :=
      (smul_eq_zero.mp h.symm).resolve_left (by norm_num)
    rw [← hv]
    change contractLeft (B v) (changeForm (changeForm.associated_neg_proof (Q := Q)) x) = 0
    rw [← changeForm_contractLeft, hzero, map_zero]
  obtain ⟨c, hscalar⟩ :=
    exists_scalar_of_exterior_contractLeft_eq_zero b (List.finRange (Module.finrank k M))
      (by simp) (e x) hc
  refine ⟨c, e.injective ?_⟩
  change e x = changeForm (changeForm.associated_neg_proof (Q := Q))
    (algebraMap k (CliffordAlgebra Q) c)
  rw [changeForm_algebraMap]
  exact hscalar


end Field

/-- The twisted centralizer of the vector subspace of a nondegenerate
finite-dimensional real Clifford algebra consists of scalars.

Blueprint: classical_and_exceptional_groups.clifford_twisted_center
-/
theorem exists_scalar_of_clifford_twisted_commutes
    {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (Q : QuadraticForm ℝ M) (hQ : Q.Nondegenerate) (x : CliffordAlgebra Q)
    (hx : ∀ v, ι Q v * x = involute x * ι Q v) :
    ∃ c : ℝ, x = algebraMap ℝ (CliffordAlgebra Q) c :=
  exists_scalar_of_clifford_twisted_commutes_over_field Q hQ x hx

end Langlands.ClassicalAndExceptionalGroups
