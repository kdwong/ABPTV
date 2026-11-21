import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAExteriorHighestWeightOrbits

/-! # Column decomposition of real Grassmannian weights -/

noncomputable section

namespace Langlands.RealCoveringGroups

private theorem exists_fin_initialIntervals_of_antitone {r q : ℕ}
    (a : Fin r → ℕ) (ha : Antitone a) (hz : ∀ i, q ≤ i.val → a i = 0) :
    ∃ (N : ℕ) (d : ℕ → ℕ), (∀ t, d t ≤ q) ∧
      ∀ i : Fin r, ((Finset.range N).filter fun t ↦ i.val < d t).card = a i := by
  let N := Finset.univ.sup a
  let d (t : ℕ) := (Finset.univ.filter fun i ↦ t < a i).sup (fun i ↦ i.val + 1)
  have hd (t : ℕ) : d t ≤ q := by
    apply Finset.sup_le
    intro i hi
    have ht := (Finset.mem_filter.mp hi).2
    by_contra! hn
    rw [hz i (by omega)] at ht
    omega
  have hiff (t : ℕ) (i : Fin r) : i.val < d t ↔ t < a i := by
    constructor
    · intro hi
      by_contra! h
      have hb : d t ≤ i.val := by
        apply Finset.sup_le
        intro j hj
        have ht := (Finset.mem_filter.mp hj).2
        by_contra! hj'
        have hle : i ≤ j := by change i.val ≤ j.val; omega
        exact (not_lt_of_ge ((ha hle).trans h)) ht
      exact (not_lt_of_ge hb) hi
    · intro hi
      have hs : i.val + 1 ≤ d t :=
        Finset.le_sup (f := fun j : Fin r ↦ j.val + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      omega
  refine ⟨N, d, hd, fun i ↦ ?_⟩
  have hi : a i ≤ N := Finset.le_sup (f := a) (Finset.mem_univ i)
  have hfilter : ((Finset.range N).filter fun t ↦ i.val < d t) = Finset.range (a i) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, hiff]
    exact ⟨And.right, fun ht ↦ ⟨ht.trans_le hi, ht⟩⟩
  rw [hfilter, Finset.card_range]

/-- Every even dominant weight with support in the first `q` planes is a
sum of the prescribed exterior column weights. The final sign is determined
by the weight and applies only to columns of full length.

Blueprint: unitary_shimura.type_a_grassmann_column_weights
-/
theorem exists_typeAGrassmannColumnSum {r q : ℕ} (m : Fin r → ℤ)
    (he : ∀ i, Even (m i)) (hdom : ∀ i j, i < j → |m j| ≤ m i)
    (hz : ∀ i, q ≤ i.val → m i = 0) :
    let neg := decide (∃ i : Fin r, m i < 0)
    ∃ (N : ℕ) (d : ℕ → ℕ), (∀ t, d t ≤ q) ∧
      (∑ t ∈ Finset.range N, typeAExteriorHighestWeight (l := r) (d t) neg) = m := by
  intro neg
  let a (i : Fin r) := (m i).natAbs / 2
  have hsign (i : Fin r) : m i < 0 ↔ neg = true ∧ i.val + 1 = r := by
    constructor
    · intro hi
      refine ⟨decide_eq_true ⟨i, hi⟩, ?_⟩
      by_contra h
      have hs : i.val + 1 < r := by omega
      let j : Fin r := ⟨i.val + 1, hs⟩
      exact (not_lt_of_ge ((abs_nonneg (m j)).trans (hdom i j (by change i.val < i.val + 1; omega)))) hi
    · rintro ⟨h, hi⟩
      obtain ⟨j, hj⟩ : ∃ j : Fin r, m j < 0 := of_decide_eq_true h
      by_cases heq : i = j
      · simpa [heq] using hj
      · have hji : j < i := by
          have hne : i.val ≠ j.val := fun h ↦ heq (Fin.ext h)
          change j.val < i.val
          omega
        exact ((not_lt_of_ge ((abs_nonneg (m i)).trans (hdom j i hji))) hj).elim
  have ha : Antitone a := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · rfl
    · have hn : 0 ≤ m i := (abs_nonneg (m j)).trans (hdom i j hlt)
      have hle : |m j| ≤ |m i| := (abs_of_nonneg hn).symm ▸ hdom i j hlt
      have hle' : (m j).natAbs ≤ (m i).natAbs := by
        exact_mod_cast (show ((m j).natAbs : ℤ) ≤ ((m i).natAbs : ℤ) by
          simpa only [Int.natCast_natAbs] using hle)
      exact Nat.div_le_div_right hle'
  have htwo (i : Fin r) : (2 : ℤ) * (a i : ℤ) = |m i| := by
    obtain ⟨k, hk⟩ := he i
    have hm : m i = 2 * k := by omega
    have hd : (m i).natAbs = 2 * k.natAbs := by simp [hm, Int.natAbs_mul]
    change (2 : ℤ) * (((m i).natAbs / 2 : ℕ) : ℤ) = _
    rw [← Int.natCast_natAbs, hd]
    have hdiv : 2 * k.natAbs / 2 = k.natAbs := Nat.mul_div_cancel_left _ (by decide)
    rw [hdiv]
    push_cast
    rfl
  obtain ⟨N, d, hd, hc⟩ := exists_fin_initialIntervals_of_antitone a ha (fun i hi ↦ by
    simp [a, hz i hi])
  refine ⟨N, d, hd, ?_⟩
  funext i
  rw [Finset.sum_apply]
  simp only [typeAExteriorHighestWeight, ← hsign]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, hc i, nsmul_eq_mul]
  by_cases hi : m i < 0
  · simp only [hi, if_true]
    linarith [htwo i, abs_of_neg hi]
  · simp only [hi, if_false]
    linarith [htwo i, abs_of_nonneg (le_of_not_gt hi)]

end Langlands.RealCoveringGroups
