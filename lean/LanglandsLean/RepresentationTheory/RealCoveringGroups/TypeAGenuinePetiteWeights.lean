import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowPolytabloids
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic

/-! # The weight calculation for genuine petite types in type A -/

noncomputable section

open Set
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι F V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
  {r k : ℕ} (p : Fin r × Bool ↪ ι)

/-- The transposition of the two entries of a prescribed coordinate plane. -/
def typeAPlaneSwap (j : Fin r) : Equiv.Perm ι :=
  Equiv.swap (p (j, false)) (p (j, true))

private def subsetTensorCoordinates (k : ℕ) :
    F ⊗[ℂ] (powersetCard ι k → ℂ) ≃ₗ[ℂ] (powersetCard ι k → F) :=
  TensorProduct.piScalarRight ℂ ℂ F (powersetCard ι k)

private theorem subsetTensorCoordinates_shift (k : ℕ) (A : Module.End ℂ F) (j : Fin r)
    (x : F ⊗[ℂ] (powersetCard ι k → ℂ)) :
    subsetTensorCoordinates k
      (TensorProduct.map A
        ((2 : ℂ) • unsignedSubsetRepresentation k (typeAPlaneSwap p j) - 1) x) =
      fun S ↦ A ((2 : ℂ) • subsetTensorCoordinates k x
        (powersetCard.map k (typeAPlaneSwap p j).toEmbedding S) - subsetTensorCoordinates k x S) := by
  induction x using TensorProduct.induction_on with
  | zero => ext S; simp
  | tmul v f =>
    funext S
    simp only [TensorProduct.map_tmul, subsetTensorCoordinates, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul]
    change ((2 : ℂ) * f (powersetCard.map k (typeAPlaneSwap p j).symm.toEmbedding S) - f S) • A v =
      (2 : ℂ) • f (powersetCard.map k (typeAPlaneSwap p j).toEmbedding S) • A v - f S • A v
    rw [show (typeAPlaneSwap p j).symm = typeAPlaneSwap p j from Equiv.symm_swap _ _,
      sub_smul, mul_smul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    funext S
    simp only [Pi.add_apply, map_sub, map_add, smul_add]
    abel

/-- In the subset realization, an occurring doubled weight has at most
$k$ coordinates of absolute value three. One nonzero subset coefficient
must meet a different column for each such coordinate. -/
theorem card_large_weight_le_of_subset_tensor
    (D : Fin r → Module.End ℂ V) (A : Fin r → Module.End ℂ F)
    (hA : ∀ j, A j * A j = 1)
    (e : V →ₗ[ℂ] F ⊗[ℂ] (powersetCard ι k → ℂ)) (he : Function.Injective e)
    (hD : ∀ j v, e (D j v) = TensorProduct.map (A j)
      ((2 : ℂ) • unsignedSubsetRepresentation k (typeAPlaneSwap p j) - 1) (e v))
    (m : Fin r → ℤ) (v : V) (hv : v ≠ 0) (hm : ∀ j, D j v = (m j : ℂ) • v) :
    (Finset.univ.filter fun j ↦ |m j| = 3).card ≤ k := by
  classical
  let f := subsetTensorCoordinates k (e v)
  have hf : f ≠ 0 := by
    intro hz
    apply hv
    apply he
    apply (subsetTensorCoordinates (ι := ι) (F := F) k).injective
    simpa only [map_zero] using hz
  obtain ⟨S, hS⟩ : ∃ S, f S ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  refine (Finset.card_le_card ?_).trans (card_filter_swap_moves_subset_le p S)
  intro j hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hfix
  change powersetCard.map k (typeAPlaneSwap p j).toEmbedding S = S at hfix
  have hd := congrArg (fun x ↦ subsetTensorCoordinates k x S) (hD j v)
  rw [hm j, map_smul, map_smul, subsetTensorCoordinates_shift, Pi.smul_apply] at hd
  change (m j : ℂ) • f S =
    A j ((2 : ℂ) • f (powersetCard.map k (typeAPlaneSwap p j).toEmbedding S) - f S) at hd
  rw [hfix, two_smul, add_sub_cancel_right] at hd
  have hsq : A j (A j (f S)) = f S := by
    rw [← Module.End.mul_apply, hA, Module.End.one_apply]
  rw [← hd, map_smul, ← hd, smul_smul] at hsq
  have hunit := smul_left_injective ℂ hS (hsq.trans (one_smul ℂ (f S)).symm)
  have hval : m j = 3 ∨ m j = -3 := by
    have habs := (Finset.mem_filter.mp hj).2
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 3)] at habs
    exact habs
  rcases hval with h | h <;> norm_num [h] at hunit

private theorem tensor_tmul_ne_zero_of_coordinates
    (x : F) (hx : x ≠ 0) (y : powersetCard ι k → ℂ) (hy : y ≠ 0) :
    x ⊗ₜ[ℂ] y ≠ 0 := by
  obtain ⟨S, hS⟩ : ∃ S, y S ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  intro h
  have he := congrArg (fun v ↦ subsetTensorCoordinates k v S) h
  simp only [subsetTensorCoordinates, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, map_zero, Pi.zero_apply] at he
  exact (smul_ne_zero hS hx) he

/-- The two-row polytabloid of degree $k+1$ changes each of the first
$k+1$ doubled weights of the spin factor by multiplication by $-3$.
All other doubled coordinates are preserved. -/
theorem exists_joint_weight_of_twoRow_tensor (hk : k + 1 ≤ r)
    (A : Fin r → Module.End ℂ F) (η : Fin r → ℤ) (x : F) (hx : x ≠ 0)
    (hη : ∀ j, A j x = (η j : ℂ) • x) :
    let E := twoRowDeletionKernel (ι := ι) k
    ∃ v : F ⊗[ℂ] E.toSubmodule, v ≠ 0 ∧ ∀ j : Fin r,
      TensorProduct.map (A j) ((2 : ℂ) • E.toRepresentation (typeAPlaneSwap p j) - 1) v =
        (((if j.val < k + 1 then -3 * η j else η j) : ℤ) : ℂ) • v := by
  let E := twoRowDeletionKernel (ι := ι) k
  obtain ⟨y, hy, hy'⟩ := exists_twoRowDeletionKernel_pair_eigenvector p hk
  refine ⟨x ⊗ₜ[ℂ] y, ?_, fun j ↦ ?_⟩
  · intro h
    have h' := DFunLike.congr_arg
      (TensorProduct.map (LinearMap.id : F →ₗ[ℂ] F) E.toSubmodule.subtype) h
    rw [TensorProduct.map_tmul, LinearMap.id_apply, map_zero] at h'
    exact tensor_tmul_ne_zero_of_coordinates x hx _ (fun he ↦ hy (Subtype.ext he)) h'
  · have hY := hy' j
    change E.toRepresentation (typeAPlaneSwap p j) y =
      (if j.val < k + 1 then (-1 : ℂ) else 1) • y at hY
    let s : ℂ := if j.val < k + 1 then -1 else 1
    have hs : E.toRepresentation (typeAPlaneSwap p j) y = s • y := hY
    have he : ((2 : ℂ) • E.toRepresentation (typeAPlaneSwap p j) - 1) y = (2 * s - 1) • y := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hs,
        smul_smul]
      simpa only [one_smul] using (sub_smul (2 * s) (1 : ℂ) y).symm
    rw [TensorProduct.map_tmul, hη, he, TensorProduct.smul_tmul_smul]
    congr 1
    by_cases hj : j.val < k + 1 <;> simp [s, hj] <;> ring

/-- The doubled coordinate of absolute value three in the first $k$
positions and of absolute value one thereafter. In the even case only
the last position can have a negative sign. -/
def typeAGenuinePetiteDoubledWeight (r k : ℕ) (negativeLast : Bool) (j : Fin r) : ℤ :=
  (if negativeLast && decide (j.val + 1 = r) then -1 else 1) *
    (if j.val < k then 3 else 1)

/-- An integral shift whose first nonzero coordinate is positive cannot
raise the stated weight if every weight has coordinates of absolute value
one or three and at most $k$ coordinates of absolute value three. In the
even case the first nonzero coordinate must precede the final coordinate. -/
theorem typeAGenuinePetite_positive_shift_violates_weight_bound
    (negativeLast : Bool) (m : Fin r → ℤ) (j : Fin r)
    (hj : negativeLast = true → j.val + 1 < r)
    (hprev : ∀ i : Fin r, i < j → m i = typeAGenuinePetiteDoubledWeight r k negativeLast i)
    (hpos : typeAGenuinePetiteDoubledWeight r k negativeLast j < m j)
    (hm : ∀ i, |m i| = 1 ∨ |m i| = 3) :
    ¬ (Finset.univ.filter fun i ↦ |m i| = 3).card ≤ k := by
  classical
  have hsign : (negativeLast && decide (j.val + 1 = r)) = false := by
    cases h : negativeLast
    · rfl
    · simp [h, (ne_of_lt (hj h))]
  by_cases hk : j.val < k
  · simp [typeAGenuinePetiteDoubledWeight, hsign, hk] at hpos
    have h := hm j
    rw [abs_of_pos (by omega : 0 < m j)] at h
    omega
  · simp [typeAGenuinePetiteDoubledWeight, hsign, hk] at hpos
    have hj₃ : |m j| = 3 := (hm j).resolve_left (by rw [abs_of_pos (by omega : 0 < m j)]; omega)
    let f : Fin (k + 1) → Fin r := fun i ↦
      if hi : i.val < k then ⟨i.val, lt_of_lt_of_le hi ((not_lt.mp hk).trans j.isLt.le)⟩ else j
    have hf : Function.Injective f := by
      intro i l he
      apply Fin.ext
      have hv := congrArg Fin.val he
      by_cases hi : i.val < k <;> by_cases hl : l.val < k <;> simp [f, hi, hl] at hv <;> omega
    have hmem (i : Fin (k + 1)) : f i ∈ Finset.univ.filter fun l ↦ |m l| = 3 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hi : i.val < k
      · have hlt : f i < j := by
          change (f i).val < j.val
          simpa [f, hi] using (show i.val < j.val by omega)
        have hi' : (f i).val < k := by simpa [f, hi]
        rw [hprev _ hlt]
        simp only [typeAGenuinePetiteDoubledWeight, if_pos hi', abs_mul]
        split <;> norm_num
      · simpa [f, hi] using hj₃
    have hcard := Fintype.card_le_of_injective (fun i ↦ ⟨f i, hmem i⟩)
      (fun _ _ h ↦ hf (congrArg Subtype.val h))
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega

/-- On an irreducible compact tensor extension, the prescribed highest
weight is determined by the two-row degree and the last-coordinate sign
once the doubled torus differential and the positive-root shifts have
been identified. Here the positive-root operators are indexed by $R$. -/
theorem exists_typeAGenuinePetite_highestWeight_of_tensor
    {R : Type*} (hk : k + 1 ≤ r)
    (negativeLast : Bool) (A : Fin r → Module.End ℂ F)
    (hA : ∀ j, A j * A j = 1)
    (D : Fin r → Module.End ℂ V) (X : R → Module.End ℂ V)
    (e : V ≃ₗ[ℂ] F ⊗[ℂ] (twoRowDeletionKernel (ι := ι) k).toSubmodule)
    (hD : ∀ j v, e (D j v) = TensorProduct.map (A j)
      ((2 : ℂ) • (twoRowDeletionKernel (ι := ι) k).toRepresentation (typeAPlaneSwap p j) - 1)
      (e v))
    (hlevels : ∀ (m : Fin r → ℤ) (v : V), v ≠ 0 →
      (∀ j, D j v = (m j : ℂ) • v) → ∀ j, |m j| = 1 ∨ |m j| = 3)
    (shift : R → Fin r → ℤ)
    (hshift : ∀ a, ∃ j : Fin r, (negativeLast = true → j.val + 1 < r) ∧
      (∀ i : Fin r, i < j → shift a i = 0) ∧ 0 < shift a j)
    (hbracket : ∀ a j, ⁅D j, X a⁆ = (shift a j : ℂ) • X a)
    (x : F) (hx : x ≠ 0)
    (hweight : ∀ j, A j x =
      ((if (j.val < k + 1) ≠ (negativeLast = true ∧ j.val + 1 = r) then (-1 : ℂ) else 1)) • x) :
    ∃ v : V, v ≠ 0 ∧
      (∀ j, D j v = (typeAGenuinePetiteDoubledWeight r (k + 1) negativeLast j : ℂ) • v) ∧
      ∀ a, X a v = 0 := by
  classical
  let E := twoRowDeletionKernel (ι := ι) k
  let inc := TensorProduct.map (LinearMap.id : F →ₗ[ℂ] F) E.toSubmodule.subtype
  let f := inc.comp e.toLinearMap
  have hf : Function.Injective f :=
    (TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id
      Subtype.val_injective).comp e.injective
  have hinc (j : Fin r) (v : F ⊗[ℂ] E.toSubmodule) :
      inc (TensorProduct.map (A j) ((2 : ℂ) • E.toRepresentation (typeAPlaneSwap p j) - 1) v) =
        TensorProduct.map (A j)
          ((2 : ℂ) • unsignedSubsetRepresentation (k + 1) (typeAPlaneSwap p j) - 1) (inc v) := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul y z =>
      simp only [inc, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
      rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  have hfD (j : Fin r) (v : V) :
      f (D j v) = TensorProduct.map (A j)
        ((2 : ℂ) • unsignedSubsetRepresentation (k + 1) (typeAPlaneSwap p j) - 1) (f v) := by
    change inc (e (D j v)) = _
    rw [hD, hinc]
    rfl
  let η (j : Fin r) : ℤ :=
    if (j.val < k + 1) ≠ (negativeLast = true ∧ j.val + 1 = r) then -1 else 1
  have hη (j : Fin r) : A j x = (η j : ℂ) • x := by
    simpa only [η, apply_ite, Int.cast_neg, Int.cast_one] using hweight j
  obtain ⟨y, hy, hy'⟩ := exists_joint_weight_of_twoRow_tensor p hk A η x hx hη
  let v := e.symm y
  have hv : v ≠ 0 := fun h ↦ hy (by simpa only [v, map_zero, LinearEquiv.apply_symm_apply] using congrArg e h)
  have heq (j : Fin r) :
      (if j.val < k + 1 then -3 * η j else η j) =
        typeAGenuinePetiteDoubledWeight r (k + 1) negativeLast j := by
    cases hneg : negativeLast <;> by_cases hlast : j.val + 1 = r <;>
      by_cases hj : j.val < k + 1 <;>
      norm_num [η, typeAGenuinePetiteDoubledWeight, hneg, hlast, hj] <;> omega
  have hvD (j : Fin r) : D j v = (typeAGenuinePetiteDoubledWeight r (k + 1) negativeLast j : ℂ) • v := by
    apply e.injective
    rw [hD, map_smul, show e v = y from e.apply_symm_apply _, hy' j, heq]
  refine ⟨v, hv, hvD, fun a ↦ ?_⟩
  by_contra hXa
  let m (j : Fin r) := typeAGenuinePetiteDoubledWeight r (k + 1) negativeLast j + shift a j
  have hm (j : Fin r) : D j (X a v) = (m j : ℂ) • X a v := by
    have h := DFunLike.congr_fun (hbracket a j) v
    change D j (X a v) - X a (D j v) = (shift a j : ℂ) • X a v at h
    rw [hvD, map_smul] at h
    change _ = ((typeAGenuinePetiteDoubledWeight r (k + 1) negativeLast j + shift a j : ℤ) : ℂ) • _
    rw [Int.cast_add, add_smul, add_comm]
    exact sub_eq_iff_eq_add.mp h
  obtain ⟨j, hj, hprev, hpos⟩ := hshift a
  exact typeAGenuinePetite_positive_shift_violates_weight_bound negativeLast m j hj
    (fun i hi ↦ by simp [m, hprev i hi]) (by dsimp only [m]; omega) (hlevels m _ hXa hm)
    (card_large_weight_le_of_subset_tensor p D A hA f hf hfD m _ hXa hm)

/-- For the trivial Weyl factor, the highest weight is the spin or
half-spin weight, with all coordinates of absolute value one half. -/
theorem exists_typeAGenuinePetite_highestWeight_of_trivial
    {R : Type*} (negativeLast : Bool)
    (D : Fin r → Module.End ℂ V) (X : R → Module.End ℂ V) (hD : ∀ j, D j * D j = 1)
    (shift : R → Fin r → ℤ)
    (hshift : ∀ a, ∃ j : Fin r, (negativeLast = true → j.val + 1 < r) ∧ 0 < shift a j)
    (hbracket : ∀ a j, ⁅D j, X a⁆ = (shift a j : ℂ) • X a)
    (v : V) (hv : v ≠ 0)
    (hvD : ∀ j, D j v = (typeAGenuinePetiteDoubledWeight r 0 negativeLast j : ℂ) • v) :
    ∀ a, X a v = 0 := by
  intro a
  by_contra hXa
  obtain ⟨j, hj, hpos⟩ := hshift a
  have hsign : (negativeLast && decide (j.val + 1 = r)) = false := by
    cases h : negativeLast
    · rfl
    · simp [h, ne_of_lt (hj h)]
  have hval : typeAGenuinePetiteDoubledWeight r 0 negativeLast j = 1 := by
    simp [typeAGenuinePetiteDoubledWeight, hsign]
  have hm : D j (X a v) = (1 + (shift a j : ℂ)) • X a v := by
    have h := DFunLike.congr_fun (hbracket a j) v
    change D j (X a v) - X a (D j v) = (shift a j : ℂ) • X a v at h
    rw [hvD, hval, Int.cast_one, one_smul] at h
    rw [add_comm, add_smul, one_smul]
    exact sub_eq_iff_eq_add.mp h
  have hs : D j (D j (X a v)) = X a v := by
    rw [← Module.End.mul_apply, hD, Module.End.one_apply]
  rw [hm, map_smul, hm, smul_smul] at hs
  have he := smul_left_injective ℂ hXa (hs.trans (one_smul ℂ _).symm)
  have hre : (1 + (shift a j : ℝ)) * (1 + (shift a j : ℝ)) = 1 := by
    exact_mod_cast he
  have hj' : (0 : ℝ) < shift a j := by exact_mod_cast hpos
  nlinarith

end Langlands.RealCoveringGroups
