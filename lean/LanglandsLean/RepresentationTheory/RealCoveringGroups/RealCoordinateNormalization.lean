import LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaParameterComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Coordinates
import Mathlib.Data.Fin.Tuple.Sort

/-! # Signed normalization of the real coordinates

Home entry: `unitary_shimura.theta_parameter_comparison`.
The real coordinates of a finite complex parameter can be placed first,
made nonnegative by independent signs, and placed in decreasing order.
The other coordinates retain nonzero imaginary part. The strict
nonunitarity alternatives in Lemma 14.6 imply the weak bound in Fact 0(a).

`finCongr h` identifies the finite index sets using the displayed equality
of their cardinalities. No coordinate is removed by this identification.
-/

noncomputable section
namespace Langlands.RealCoveringGroups

/-- A real complex number equals its absolute real part or its negative. -/
theorem eq_abs_re_or_neg_abs_re_of_im_eq_zero (z : ℂ) (hz : z.im = 0) :
    z = ((|z.re| : ℝ) : ℂ) ∨ z = -((|z.re| : ℝ) : ℂ) := by
  rcases le_total 0 z.re with hp | hn
  · left
    apply Complex.ext <;> simp [abs_of_nonneg hp, hz]
  · right
    apply Complex.ext <;> simp [abs_of_nonpos hn, hz]

/-- A signed permutation separates the real coordinates, makes them
nonnegative, and places them in decreasing order. Repeated and zero
coordinates, and an empty real-coordinate block, are retained. -/
theorem exists_signed_real_coordinate_block {n : ℕ} (ν : Fin n → ℂ) :
    ∃ (m s : ℕ) (h : m + s = n) (x : Fin m → ℝ) (z : Fin s → ℂ),
      (∀ i, 0 ≤ x i) ∧ Antitone x ∧ (∀ i, (z i).im ≠ 0) ∧
      SignedCoordinateEquivalent (fun i ↦ ν (finCongr h i))
        (Fin.append (fun i ↦ (x i : ℂ)) z) := by
  classical
  let p : Fin n → Prop := fun i ↦ (ν i).im = 0
  let I := {i : Fin n // p i}
  let J := {i : Fin n // ¬p i}
  let m := Fintype.card I
  let s := Fintype.card J
  let eI : Fin m ≃ I := (Fintype.equivFin I).symm
  let eJ : Fin s ≃ J := (Fintype.equivFin J).symm
  let f : Fin m → ℝ := fun i ↦ -|(ν (eI i).val).re|
  let eR : Fin m ≃ I := (Tuple.sort f).trans eI
  let x : Fin m → ℝ := fun i ↦ |(ν (eR i).val).re|
  let z : Fin s → ℂ := fun i ↦ ν (eJ i).val
  let E : Fin (m + s) ≃ Fin n := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr eR eJ).trans (Equiv.sumCompl p))
  have hc : m + s = n := by
    have h := Fintype.card_congr E
    simpa only [Fintype.card_fin] using h
  have hleft (i : Fin m) : E (Fin.castAdd s i) = (eR i).val := by
    simp [E]
    rfl
  have hright (i : Fin s) : E (Fin.natAdd m i) = (eJ i).val := by
    simp [E]
    rfl
  refine ⟨m, s, hc, x, z, fun i ↦ abs_nonneg _, ?_, ?_, ?_⟩
  · intro a b hab
    have h := Tuple.monotone_sort f hab
    change -x a ≤ -x b at h
    exact neg_le_neg_iff.mp h
  · intro i
    exact (eJ i).property
  · have hsign (j : Fin (m + s)) :
        ν (E j) = Fin.append (fun i ↦ (x i : ℂ)) z j ∨
          ν (E j) = -Fin.append (fun i ↦ (x i : ℂ)) z j := by
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · rw [hleft, Fin.append_left]
        exact eq_abs_re_or_neg_abs_re_of_im_eq_zero _ (eR i).property
      · rw [hright, Fin.append_right]
        exact Or.inl rfl
    refine ⟨(finCongr hc).trans E.symm, ?_⟩
    intro i
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
      hsign (E.symm (finCongr hc i))

/-- A signed-invariant property satisfying the ordered-block bound of
Lemma 14.8 satisfies the absolute bound at every real coordinate. The
normalization and the passage to arbitrary parameters are conclusions. -/
theorem real_coordinate_bound_of_signed_ordered_blocks
    (U : ∀ n : ℕ, (Fin n → ℂ) → Prop)
    (hW : ∀ n (ν lam : Fin n → ℂ), SignedCoordinateEquivalent ν lam →
      U n ν → U n lam)
    (hbound : ∀ (r s : ℕ) (x : Fin (r + 1) → ℝ) (z : Fin s → ℂ),
      (∀ i : Fin r, x i.succ ≤ x i.castSucc) →
      0 ≤ x (Fin.last r) → (∀ i, (z i).im ≠ 0) →
      U (r + 1 + s) (Fin.append (fun i ↦ (x i : ℂ)) z) →
      x 0 ≤ (r + 1 : ℕ) - (1 / 2 : ℝ)) :
    ∀ n (ν : Fin n → ℂ), U n ν →
      ∀ i, (ν i).im = 0 → |(ν i).re| ≤ (n : ℝ) - 1 / 2 := by
  intro n ν hu i hi
  obtain ⟨m, s, h, x, z, hx, hanti, hz, hsig⟩ := exists_signed_real_coordinate_block ν
  subst n
  change SignedCoordinateEquivalent ν (Fin.append (fun i ↦ (x i : ℂ)) z) at hsig
  have hu' := hW (m + s) ν (Fin.append (fun i ↦ (x i : ℂ)) z) hsig hu
  have hall : ∀ j : Fin (m + s),
      (Fin.append (fun i ↦ (x i : ℂ)) z j).im = 0 →
      |(Fin.append (fun i ↦ (x i : ℂ)) z j).re| ≤ (m + s : ℕ) - (1 / 2 : ℝ) := by
    refine Fin.addCases ?_ ?_
    · intro k hk
      cases m with
      | zero => exact Fin.elim0 k
      | succ r =>
        have hb := hbound r s x z (fun j ↦ hanti j.castSucc_le_succ) (hx (Fin.last r)) hz hu'
        have hki : x k ≤ x 0 := hanti (Fin.zero_le k)
        rw [Fin.append_left, Complex.ofReal_re, abs_of_nonneg (hx k)]
        have hsize : (r + 1 : ℕ) - (1 / 2 : ℝ) ≤
            (r + 1 + s : ℕ) - (1 / 2 : ℝ) := by
          push_cast
          linarith [show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s]
        exact hki.trans (hb.trans hsize)
    · intro k hk
      exact False.elim ((hz k) (by simpa only [Fin.append_right] using hk))
  obtain ⟨e, he⟩ := hsig
  rcases he i with h | h
  · have hj : (Fin.append (fun i ↦ (x i : ℂ)) z (e i)).im = 0 := by
      rwa [h] at hi
    simpa only [h] using hall (e i) hj
  · have hj : (Fin.append (fun i ↦ (x i : ℂ)) z (e i)).im = 0 := by
      have hh := congrArg Complex.im h
      rw [hi, Complex.neg_im] at hh
      linarith
    simpa only [h, Complex.neg_re, abs_neg] using hall (e i) hj

/-- Fact 0(a) follows from the two strict alternatives in Lemma 14.6
and signed Weyl invariance. The parameter may have nonreal coordinates.

Blueprint: unitary_shimura.orthogonal_spherical_bound
-/
theorem fact0a_of_lemma146
    (U : ∀ n : ℕ, (Fin n → ℂ) → Prop)
    (hW : ∀ n (ν lam : Fin n → ℂ), SignedCoordinateEquivalent ν lam → U n ν → U n lam)
    (h146 : ∀ (r s : ℕ) (x : Fin (r + 1) → ℝ) (z : Fin s → ℂ),
      (∀ i : Fin r, x i.succ ≤ x i.castSucc) →
      0 ≤ x (Fin.last r) → (∀ i, (z i).im ≠ 0) →
      (1 / 2 < x (Fin.last r) ∨ ∃ i : Fin r, 1 < x i.castSucc - x i.succ) →
      ¬ U (r + 1 + s) (Fin.append (fun i ↦ (x i : ℂ)) z))
    (n : ℕ) (ν : Fin n → ℂ) (hu : U n ν) :
    ∀ i, (ν i).im = 0 → |(ν i).re| ≤ (n : ℝ) - 1 / 2 := by
  apply real_coordinate_bound_of_signed_ordered_blocks U hW _ n ν hu
  intro r s x z horder hnonneg hz hunit
  by_contra! hlarge
  exact h146 r s x z horder hnonneg hz
    (typeB_violation_of_first_coordinate_gt x hlarge).symm hunit

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.eq_abs_re_or_neg_abs_re_of_im_eq_zero
#print axioms Langlands.RealCoveringGroups.exists_signed_real_coordinate_block

#print axioms Langlands.RealCoveringGroups.real_coordinate_bound_of_signed_ordered_blocks
#print axioms Langlands.RealCoveringGroups.fact0a_of_lemma146
