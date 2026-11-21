import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Tactic

/-! # Joint signs in the spin and half-spin factors -/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {J F : Type*} [Fintype J] [AddCommGroup F] [Module ℂ F]

/-- Commuting involutions on a nonzero complex vector space have a
common eigenvector with eigenvalues in $\{1,-1\}$. -/
theorem exists_joint_sign_eigenvector [Nontrivial F]
    (A : J → Module.End ℂ F) (hA : ∀ j, A j * A j = 1)
    (hcomm : ∀ i j, Commute (A i) (A j)) :
    ∃ (η : J → ℂ) (v : F), v ≠ 0 ∧ ∀ j,
      (η j = 1 ∨ η j = -1) ∧ A j v = η j • v := by
  classical
  suffices aux : ∀ s : Finset J, ∃ (η : J → ℂ) (v : F), v ≠ 0 ∧ ∀ j ∈ s,
      (η j = 1 ∨ η j = -1) ∧ A j v = η j • v by
    obtain ⟨η, v, hv, h⟩ := aux Finset.univ
    exact ⟨η, v, hv, fun j ↦ h j (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v, hv⟩ := exists_ne (0 : F)
    exact ⟨fun _ ↦ 1, v, hv, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨η, v, hv, hη⟩ := ih
    have hsquare : A j (A j v) = v := by
      rw [← Module.End.mul_apply, hA, Module.End.one_apply]
    by_cases h : A j v + v = 0
    · refine ⟨Function.update η j (-1), v, hv, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Function.update_self, neg_one_smul, or_true, true_and]
        exact eq_neg_of_add_eq_zero_left h
      · have hij : i ≠ j := fun e ↦ hj (e ▸ hi)
        simpa only [Function.update_of_ne hij] using hη i hi
    · refine ⟨Function.update η j 1, A j v + v, h, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Function.update_self, true_or, true_and, one_smul, map_add, hsquare]
        exact add_comm _ _
      · have hij : i ≠ j := fun e ↦ hj (e ▸ hi)
        rw [Function.update_of_ne hij]
        refine ⟨(hη i hi).1, ?_⟩
        have hc := DFunLike.congr_fun (hcomm i j).eq v
        change A i (A j v) = A j (A i v) at hc
        rw [map_add, hc, (hη i hi).2, map_smul, smul_add]

/-- A diagonal conjugation that reverses the chosen planes sends a
joint eigenvector to the eigenvector with the corresponding signs
reversed. In even dimension the allowable reversals have product one. -/
theorem exists_joint_sign_eigenvector_of_reversals
    (A : J → Module.End ℂ F) (evenDimension : Bool)
    (hreverse : ∀ s : J → ℂ, (∀ j, s j = 1 ∨ s j = -1) →
      (evenDimension = true → ∏ j, s j = 1) →
      ∃ T : F ≃ₗ[ℂ] F, ∀ j v, A j (T v) = s j • T (A j v))
    (η η' : J → ℂ) (hη : ∀ j, η j = 1 ∨ η j = -1) (hη' : ∀ j, η' j = 1 ∨ η' j = -1)
    (hprod : evenDimension = true → (∏ j, η j) = ∏ j, η' j)
    (v : F) (hv : v ≠ 0) (hvη : ∀ j, A j v = η j • v) :
    ∃ w : F, w ≠ 0 ∧ ∀ j, A j w = η' j • w := by
  let s (j : J) := η' j * η j
  have hs (j : J) : s j = 1 ∨ s j = -1 := by
    rcases hη j with h | h <;> rcases hη' j with h' | h' <;> norm_num [s, h, h']
  have hsprod (h : evenDimension = true) : ∏ j, s j = 1 := by
    rw [show (∏ j, s j) = (∏ j, η' j) * ∏ j, η j from Finset.prod_mul_distrib, ← hprod h,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    rcases hη j with h | h <;> norm_num [h]
  obtain ⟨T, hT⟩ := hreverse s hs hsprod
  refine ⟨T v, fun h ↦ hv (T.injective (h.trans (map_zero T).symm)), fun j ↦ ?_⟩
  rw [hT, hvη, map_smul, smul_smul]
  congr 1
  rcases hη j with h | h <;> norm_num [s, h]

/-- The doubled first-coordinate magnitudes are obtained by reversing the
spin signs in the first $k$ planes. The product of those $k$ reversals is
$(-1)^k$. -/
theorem typeA_prod_first_plane_reversals {r k : ℕ} (hk : k ≤ r) :
    (∏ j : Fin r, if j.val < k then (-1 : ℂ) else 1) = (-1 : ℂ) ^ k := by
  classical
  let s := Finset.univ.filter fun j : Fin r ↦ j.val < k
  let e : Fin k ≃ s := Equiv.ofBijective
    (fun j ↦ ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩) (by
      constructor
      · intro i j h
        exact Fin.ext (congrArg (fun t : s ↦ t.val.val) h)
      · intro j
        refine ⟨⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩, Subtype.ext (Fin.ext rfl)⟩)
  have hcard : s.card = k := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_congr e).symm
  rw [← Finset.prod_filter, Finset.prod_const]
  exact congrArg ((-1 : ℂ) ^ ·) hcard

/-- The signs required on the spin factor for the degree-$k$ highest
weight are the reversals of the first $k$ signs, with the additional
prescribed sign in the last place. -/
theorem typeA_prod_spin_signs_for_petite_weight {r k : ℕ} (hr : 0 < r) (hk : k ≤ r)
    (negativeLast : Bool) :
    (∏ i : Fin r, if (i.val < k) ≠ (negativeLast = true ∧ i.val + 1 = r) then
      (-1 : ℂ) else 1) = (-1 : ℂ) ^ k * (if negativeLast then -1 else 1) := by
  classical
  let a (i : Fin r) := if i.val < k then (-1 : ℂ) else 1
  let b (i : Fin r) := if negativeLast = true ∧ i.val + 1 = r then (-1 : ℂ) else 1
  have hprod : (∏ i : Fin r, if (i.val < k) ≠ (negativeLast = true ∧ i.val + 1 = r) then
      (-1 : ℂ) else 1) = (∏ i, a i) * ∏ i, b i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h₁ : i.val < k <;> by_cases h₂ : negativeLast = true ∧ i.val + 1 = r <;>
      norm_num [a, b, h₁, h₂]
  rw [hprod, typeA_prod_first_plane_reversals hk]
  congr 1
  cases h : negativeLast
  · simp [b, h]
  · let l : Fin r := ⟨r - 1, by omega⟩
    have he (i : Fin r) : i.val + 1 = r ↔ i = l := by
      constructor
      · intro hi
        apply Fin.ext
        change i.val = r - 1
        omega
      · rintro rfl
        change r - 1 + 1 = r
        omega
    simpa only [b, h, true_and, he, if_true] using
      (Fintype.prod_ite_eq' l (fun _ ↦ (-1 : ℂ)))

/-- The prescribed degree-$k$ joint sign is available in odd dimension.
In even dimension it is available when its product equals the sign of
the half-spin factor. -/
theorem exists_typeA_spin_eigenvector_for_petite_weight [Nontrivial F] {r k : ℕ}
    (hr : 0 < r) (hk : k ≤ r) (evenDimension negativeLast : Bool) (ε : ℂ)
    (A : Fin r → Module.End ℂ F) (hA : ∀ j, A j * A j = 1)
    (hcomm : ∀ i j, Commute (A i) (A j))
    (hreverse : ∀ s : Fin r → ℂ, (∀ j, s j = 1 ∨ s j = -1) →
      (evenDimension = true → ∏ j, s j = 1) →
      ∃ T : F ≃ₗ[ℂ] F, ∀ j v, A j (T v) = s j • T (A j v))
    (hparity : evenDimension = true →
      (-1 : ℂ) ^ k * (if negativeLast then -1 else 1) = ε)
    (hcentral : evenDimension = true → ∀ η : Fin r → ℂ, ∀ v : F, v ≠ 0 →
      (∀ j, A j v = η j • v) → ∏ j, η j = ε) :
    ∃ v : F, v ≠ 0 ∧ ∀ i, A i v =
      (if (i.val < k) ≠ (negativeLast = true ∧ i.val + 1 = r) then (-1 : ℂ) else 1) • v := by
  classical
  let s (i : Fin r) :=
    if (i.val < k) ≠ (negativeLast = true ∧ i.val + 1 = r) then (-1 : ℂ) else 1
  obtain ⟨η, x, hx, hη⟩ := exists_joint_sign_eigenvector A hA hcomm
  have hs (i : Fin r) : s i = 1 ∨ s i = -1 := by unfold s; split <;> simp
  have hprod (he : evenDimension = true) : (∏ i, η i) = ∏ i, s i := by
    rw [hcentral he η x hx (fun i ↦ (hη i).2)]
    exact ((typeA_prod_spin_signs_for_petite_weight hr hk negativeLast).trans (hparity he)).symm
  exact exists_joint_sign_eigenvector_of_reversals A evenDimension hreverse
    η s (fun i ↦ (hη i).1) hs hprod x hx (fun i ↦ (hη i).2)

end Langlands.RealCoveringGroups
