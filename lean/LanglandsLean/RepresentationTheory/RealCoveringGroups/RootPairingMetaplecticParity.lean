import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootPairingLengthComparison

/-!
# Maximal root lengths and the parity of reciprocal relative lengths

The home entry is `unitary_shimura.associated_root_datum_and_cartan_image`.
The integer lengths of the canonical positive root form have exactly the same
order as the real canonical squared lengths. The root-length classification
then identifies odd reciprocal relative lengths with the type-G2-or-long-root
criterion. No metaplectic parity criterion is assumed.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

section Real

variable {κ U V : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] (Q : RootPairing κ ℝ U V)
  [Fintype κ] [Q.IsCrystallographic]

/-- The integer canonical positive-form length casts to the real canonical
squared root length.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem cast_posRootForm_rootLength (i : κ) :
    ((Q.posRootForm ℤ).rootLength i : ℝ) = Q.RootForm (Q.root i) (Q.root i) := by
  exact (Q.posRootForm ℤ).algebraMap_rootLength i

/-- Integer positive-form lengths and real canonical squared lengths have the
same order.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem posRootForm_rootLength_le_iff (i j : κ) :
    (Q.posRootForm ℤ).rootLength i ≤ (Q.posRootForm ℤ).rootLength j ↔
      Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root j) (Q.root j) := by
  rw [← cast_posRootForm_rootLength Q i, ← cast_posRootForm_rootLength Q j]
  exact Int.cast_le.symm

end Real

section Rational

variable {ι X Y : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] (P : RootPairing ι ℚ X Y)
  [Fintype ι]

private theorem rootForm_root_pos (i : ι) : 0 < P.RootForm (P.root i) (P.root i) :=
  P.rootForm_pos_of_ne_zero (P.rootSpanMem ℚ i).property (P.ne_zero i)

/-- Relative length one is precisely the maximal-root condition when the
normalizing root is maximal.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem relativeRootLength_eq_one_iff_maximal (long i : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long)) :
    relativeRootLength P long i = 1 ↔
      ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root i) (P.root i) := by
  unfold relativeRootLength
  rw [div_eq_one_iff_eq (ne_of_gt (rootForm_root_pos P long))]
  constructor
  · intro h j
    rw [h]
    exact hmax j
  · intro h
    exact le_antisymm (hmax i) (h long)

open scoped Classical in
/-- For the associated dual datum the coroot multiplier is two at a
maximal-length root and one at every other root.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associatedDualScaling_multiplier_of_maximal [P.IsNotG2] (long i : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long)) :
    2 * relativeRootLength P long i =
      if ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root i) (P.root i)
      then 2 else 1 := by
  rcases relativeRootLength_eq_one_or_half P long hmax i with h | h
  · rw [h, if_pos ((relativeRootLength_eq_one_iff_maximal P long i hmax).mp h), mul_one]
  · have hn : ¬ ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root i) (P.root i) := by
      rw [← relativeRootLength_eq_one_iff_maximal P long i hmax, h]
      norm_num
    rw [h, if_neg hn]
    norm_num

/-- In type G2, normalization by any maximal root gives relative lengths one
or one third, not just normalization by the distinguished embedded-G2 root.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem relativeRootLength_eq_one_or_third_of_maximal [P.IsG2] (long : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (i : ι) : relativeRootLength P long i = 1 ∨ relativeRootLength P long i = 1 / 3 := by
  obtain ⟨l, hl⟩ := exists_relativeRootLength_eq_one_or_third P
  have hpos := rootForm_root_pos P l
  have he : P.RootForm (P.root long) (P.root long) = P.RootForm (P.root l) (P.root l) := by
    rcases hl long with h | h
    · exact (div_eq_one_iff_eq (ne_of_gt hpos)).mp h
    · unfold relativeRootLength at h
      have hmul := (div_eq_iff (ne_of_gt hpos)).mp h
      have hle := hmax l
      linarith
  simpa only [relativeRootLength, he] using hl i

/-- The reciprocal integer of a relative length is odd exactly in type G2 or
for a maximal root. The reciprocal possibilities are derived from the root
system classification, not assumed as a parity criterion.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem isG2_or_maximal_iff_odd_reciprocal
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (long i : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (t : ℤ) (ht : (t : ℚ) * relativeRootLength P long i = 1) :
    (P.IsG2 ∨ ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root i) (P.root i)) ↔
      ¬ (2 : ℤ) ∣ t := by
  by_cases hG : P.IsG2
  · let _ := hG
    have htodd : ¬ (2 : ℤ) ∣ t := by
      rcases relativeRootLength_eq_one_or_third_of_maximal P long hmax i with h | h
      · rw [h, mul_one] at ht
        have he : t = 1 := by exact_mod_cast ht
        simp [he]
      · rw [h] at ht
        have he : t = 3 := by exact_mod_cast (show (t : ℚ) = 3 by linarith)
        simp [he]
    exact ⟨fun _ ↦ htodd, fun _ ↦ Or.inl hG⟩
  · let _ : P.IsNotG2 := P.not_isG2_iff_isNotG2.mp hG
    rw [or_iff_right hG, ← relativeRootLength_eq_one_iff_maximal P long i hmax]
    rcases relativeRootLength_eq_one_or_half P long hmax i with h | h
    · rw [h, mul_one] at ht
      have he : t = 1 := by exact_mod_cast ht
      simp [h, he]
    · rw [h] at ht
      have he : t = 2 := by exact_mod_cast (show (t : ℚ) = 2 by linarith)
      norm_num [h, he]

/-- Each relative squared root length has an integral reciprocal. The root
classification constructs the reciprocal as one, two, or three.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem exists_integral_relativeRootLength_reciprocal
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (long : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long)) :
    ∃ t : ι → ℤ, ∀ i, (t i : ℚ) * relativeRootLength P long i = 1 := by
  classical
  have hex (i : ι) : ∃ t : ℤ, (t : ℚ) * relativeRootLength P long i = 1 := by
    by_cases hG : P.IsG2
    · let _ := hG
      rcases relativeRootLength_eq_one_or_third_of_maximal P long hmax i with h | h
      · exact ⟨1, by norm_num [h]⟩
      · exact ⟨3, by norm_num [h]⟩
    · let _ : P.IsNotG2 := P.not_isG2_iff_isNotG2.mp hG
      rcases relativeRootLength_eq_one_or_half P long hmax i with h | h
      · exact ⟨1, by norm_num [h]⟩
      · exact ⟨2, by norm_num [h]⟩
  choose t ht using hex
  exact ⟨t, ht⟩

end Rational

section Comparison

variable {ι κ X Y U V : Type*}
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  (P : RootPairing ι ℚ X Y) (Q : RootPairing κ ℝ U V)
  [Fintype ι] [Fintype κ]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible]

/-- The already-proved type-G2-or-long-root metaplectic criterion becomes the
odd-reciprocal-length criterion after Cartan-integer comparison. The hypothesis
is the geometric root criterion, not the parity assertion being proved.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem metaplectic_iff_odd_reciprocal_of_root_criterion
    (e : ι ≃ κ)
    (hpair : ∀ i j, Q.pairingIn ℤ (e i) (e j) = P.pairingIn ℤ i j)
    (long i : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (t : ℤ) (ht : (t : ℚ) * relativeRootLength P long i = 1)
    (metaplectic : Prop)
    (hcriterion : metaplectic ↔ Q.IsG2 ∨
      ∀ j, (Q.posRootForm ℤ).rootLength j ≤ (Q.posRootForm ℤ).rootLength (e i)) :
    metaplectic ↔ ¬ (2 : ℤ) ∣ t := by
  rw [hcriterion, ← isG2_iff_of_pairingIn P Q e hpair]
  have hlength : (∀ j, (Q.posRootForm ℤ).rootLength j ≤
        (Q.posRootForm ℤ).rootLength (e i)) ↔
      ∀ k, P.RootForm (P.root k) (P.root k) ≤ P.RootForm (P.root i) (P.root i) := by
    simp only [posRootForm_rootLength_le_iff Q]
    exact (maximal_root_length_iff_of_pairingIn P Q e hpair i).symm
  rw [hlength]
  exact isG2_or_maximal_iff_odd_reciprocal P long i hmax t ht

/-- The two geometric criteria together determine the parity of every reciprocal length.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem metaplectic_iff_odd_of_root_cases
    (e : ι ≃ κ) (hpair : ∀ i j, Q.pairingIn ℤ (e i) (e j) = P.pairingIn ℤ i j)
    (long : ι) (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (t : ι → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    (m : κ → Prop) (hn : Q.IsNotG2 → ∀ i, m i ↔ ∀ j,
      (Q.posRootForm ℤ).rootLength j ≤ (Q.posRootForm ℤ).rootLength i)
    (hg : Q.IsG2 → ∀ i, m i) (i : ι) : m (e i) ↔ ¬ (2 : ℤ) ∣ t i := by
  apply metaplectic_iff_odd_reciprocal_of_root_criterion P Q e hpair long i hmax (t i) (ht i)
  by_cases h : Q.IsG2
  · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ hg h _⟩
  · simpa only [h, false_or] using hn (Q.not_isG2_iff_isNotG2.mp h) (e i)

open scoped Classical in
/-- In the dual case the multipliers and the Cartan pairings of
the rational associated datum satisfy the scaling identity with
the integral pairings and metaplectic criterion of the real system.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associatedDualRootDatum_pairing_scale_of_real
    [P.IsRootSystem] [P.IsNotG2] (e : ι ≃ κ)
    (hpair : ∀ i j, Q.pairingIn ℤ (e i) (e j) = P.pairingIn ℤ i j)
    (long : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (i j : ι) :
    let d (k : ι) : ℤ :=
      if Q.IsG2 ∨ ∀ l, (Q.posRootForm ℤ).rootLength l ≤ (Q.posRootForm ℤ).rootLength (e k)
      then 2 else 1
    d i * (associatedDualRootDatum P long hmax).pairing i j =
      d j * Q.pairingIn ℤ (e i) (e j) := by
  intro d
  have hnot : ¬ Q.IsG2 := fun h ↦
    (P.not_isG2_iff_isNotG2.mpr inferInstance) ((isG2_iff_of_pairingIn P Q e hpair).mpr h)
  have hd (k : ι) : (d k : ℚ) = 2 * relativeRootLength P long k := by
    rw [associatedDualScaling_multiplier_of_maximal P long k hmax]
    have hlength := maximal_root_length_iff_of_pairingIn P Q e hpair k
    simp only [← posRootForm_rootLength_le_iff] at hlength
    by_cases h : ∀ l, P.RootForm (P.root l) (P.root l) ≤ P.RootForm (P.root k) (P.root k)
    · simp [d, h, hlength.mp h]
    · have hshort : ¬ ∀ l, (Q.posRootForm ℤ).rootLength l ≤
          (Q.posRootForm ℤ).rootLength (e k) := fun he ↦ h (hlength.mpr he)
      have hparity : ¬ (Q.IsG2 ∨ ∀ l, (Q.posRootForm ℤ).rootLength l ≤
          (Q.posRootForm ℤ).rootLength (e k)) := fun he ↦ he.elim hnot hshort
      simp only [d, if_neg hparity, if_neg h, Int.cast_one]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_mul, hd, hd, hpair]
  change _ = _ * algebraMap ℤ ℚ (P.pairingIn ℤ i j)
  rw [P.algebraMap_pairingIn]
  exact associatedDualRootDatum_pairing_scale P long hmax i j

open scoped Classical in
/-- When all the real roots have metaplectic parity, the retained
associated datum satisfies the scaling identity with multiplier two
and the integral Cartan entries of the real system.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associatedRootDatum_pairing_scale_of_real [P.IsRootSystem] (e : ι ≃ κ)
    (hpair : ∀ i j, Q.pairingIn ℤ (e i) (e j) = P.pairingIn ℤ i j)
    (hall : ∀ k, Q.IsG2 ∨ ∀ l,
      (Q.posRootForm ℤ).rootLength l ≤ (Q.posRootForm ℤ).rootLength (e k))
    (i j : ι) :
    let d (k : ι) : ℤ :=
      if Q.IsG2 ∨ ∀ l, (Q.posRootForm ℤ).rootLength l ≤ (Q.posRootForm ℤ).rootLength (e k)
      then 2 else 1
    d i * (associatedRootDatum P).pairing i j = d j * Q.pairingIn ℤ (e i) (e j) := by
  intro d
  have hd (k : ι) : d k = 2 := if_pos (hall k)
  rw [hd, hd, hpair]
  apply Int.cast_injective (α := ℚ)
  push_cast
  change _ = _ * algebraMap ℤ ℚ (P.pairingIn ℤ i j)
  rw [P.algebraMap_pairingIn]
  exact associatedRootDatum_pairing_scale P i j

open scoped Classical in
/-- The Cartan entries of Definition 6.1 satisfy the scaling identity
with the metaplectic multipliers of the corresponding real roots.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associated_pairing_scale_of_real [P.IsRootSystem] (e : ι ≃ κ)
    (hpair : ∀ i j, Q.pairingIn ℤ (e i) (e j) = P.pairingIn ℤ i j)
    (long : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (i j : ι) :
    let d (k : ι) : ℤ :=
      if Q.IsG2 ∨ ∀ l, (Q.posRootForm ℤ).rootLength l ≤ (Q.posRootForm ℤ).rootLength (e k)
      then 2 else 1
    let p := if h : (∀ k, relativeRootLength P long k = 1) ∨ P.IsG2 then
      (associatedRootDatum P).pairing i j
    else
      letI := P.not_isG2_iff_isNotG2.mp (fun hG₂ ↦ h (Or.inr hG₂))
      (associatedDualRootDatum P long hmax).pairing i j
    d i * p = d j * Q.pairingIn ℤ (e i) (e j) := by
  classical
  intro d p
  by_cases h : (∀ k, relativeRootLength P long k = 1) ∨ P.IsG2
  · have hp : p = (associatedRootDatum P).pairing i j := dif_pos h
    rw [hp]
    apply associatedRootDatum_pairing_scale_of_real P Q e hpair _ i j
    intro k
    rcases h with heq | hG₂
    · right
      simp only [posRootForm_rootLength_le_iff]
      apply (maximal_root_length_iff_of_pairingIn P Q e hpair k).mp
      have hn : P.RootForm (P.root long) (P.root long) ≠ 0 :=
        RootPairing.IsAnisotropic.rootForm_root_ne_zero long
      have he : P.RootForm (P.root k) (P.root k) = P.RootForm (P.root long) (P.root long) := by
        simpa only [one_mul] using (div_eq_iff hn).mp (heq k)
      simpa only [he] using hmax
    · exact Or.inl ((isG2_iff_of_pairingIn P Q e hpair).mp hG₂)
  · letI := P.not_isG2_iff_isNotG2.mp (fun hG₂ ↦ h (Or.inr hG₂))
    have hp : p = (associatedDualRootDatum P long hmax).pairing i j := dif_neg h
    rw [hp]
    exact associatedDualRootDatum_pairing_scale_of_real P Q e hpair long hmax i j

end Comparison

end Langlands.RealCoveringGroups
