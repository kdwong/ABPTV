import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! # Extremal exterior tensor weights for paired orthogonal coordinates -/

noncomputable section

open Module Set

namespace Langlands.RealCoveringGroups

section Coordinates

variable {ι J : Type*} [Fintype ι] [DecidableEq J]

/-- The $i$th weight coordinate of a tensor of two coordinate wedges.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
def orthogonalExteriorPairWeight (p q : ι → J) (S T : Finset J) (i : ι) : ℤ :=
  (if p i ∈ S then 1 else 0) - (if q i ∈ S then 1 else 0) +
    ((if p i ∈ T then 1 else 0) - (if q i ∈ T then 1 else 0))

omit [Fintype ι] in
private theorem orthogonalExteriorPairWeight_two
    (p q : ι → J) (S T : Finset J) (i : ι)
    (h : orthogonalExteriorPairWeight p q S T i = 2) :
    p i ∈ S ∧ q i ∉ S ∧ p i ∈ T ∧ q i ∉ T := by
  unfold orthogonalExteriorPairWeight at h
  split_ifs at h <;> norm_num at h <;> tauto

/-- The given integral weight with coordinates in $\{0,1,2\}$ is attained
at exactly one tensor of coordinate wedges in the indicated two degrees.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem existsUnique_orthogonalExteriorPairWeight
    (p q : ι → J) (hp : Function.Injective p) (hpq : ∀ i j, p i ≠ q j)
    (m : ι → ℤ) (hm : ∀ i, m i = 0 ∨ m i = 1 ∨ m i = 2) :
    ∃! ST : Finset J × Finset J,
      ST.1.card = (Finset.univ.filter fun i ↦ m i ≠ 0).card ∧
      ST.2.card = (Finset.univ.filter fun i ↦ m i = 2).card ∧
      ∀ i, orthogonalExteriorPairWeight p q ST.1 ST.2 i = m i := by
  classical
  let S₀ := (Finset.univ.filter fun i ↦ m i ≠ 0).image p
  let T₀ := (Finset.univ.filter fun i ↦ m i = 2).image p
  have hS (i : ι) : p i ∈ S₀ ↔ m i ≠ 0 := by
    simp [S₀, Finset.mem_image, hp.eq_iff]
  have hT (i : ι) : p i ∈ T₀ ↔ m i = 2 := by
    simp [T₀, Finset.mem_image, hp.eq_iff]
  have hSq (i : ι) : q i ∉ S₀ := by
    intro h
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
    exact hpq j i he
  have hTq (i : ι) : q i ∉ T₀ := by
    intro h
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
    exact hpq j i he
  have hs : S₀.card = (Finset.univ.filter fun i ↦ m i ≠ 0).card :=
    Finset.card_image_of_injective _ hp
  have ht : T₀.card = (Finset.univ.filter fun i ↦ m i = 2).card :=
    Finset.card_image_of_injective _ hp
  refine ⟨(S₀, T₀), ⟨hs, ht, fun i ↦ ?_⟩, ?_⟩
  · rcases hm i with h | h | h <;>
      simp [orthogonalExteriorPairWeight, hS, hT, hSq, hTq, h]
  · rintro ⟨S, T⟩ ⟨hSc, hTc, hST⟩
    have hleT : T₀ ⊆ T := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have h : m i = 2 := (Finset.mem_filter.mp hi).2
      exact (orthogonalExteriorPairWeight_two p q S T i ((hST i).trans h)).2.2.1
    have hTe : T₀ = T := Finset.eq_of_subset_of_card_le hleT (hTc.trans ht.symm).le
    have hleS : S₀ ⊆ S := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have hne : m i ≠ 0 := (Finset.mem_filter.mp hi).2
      rcases (hm i).resolve_left hne with h | h
      · have hpt : p i ∉ T := by rw [← hTe, hT, h]; decide
        have hqt : q i ∉ T := hTe ▸ hTq i
        have he := hST i
        rw [h] at he
        simp only [orthogonalExteriorPairWeight, if_neg hpt, if_neg hqt, sub_self, add_zero] at he
        by_contra hp'
        rw [if_neg hp'] at he
        split at he <;> norm_num at he
      · exact (orthogonalExteriorPairWeight_two p q S T i ((hST i).trans h)).1
    have hSe : S₀ = S := Finset.eq_of_subset_of_card_le hleS (hSc.trans hs.symm).le
    exact Prod.ext hSe.symm hTe.symm

end Coordinates



section OrientedWeights

variable {ι J : Type*} [Fintype ι] [DecidableEq J]

omit [Fintype ι] in
private theorem orthogonalExteriorPairWeight_swap
    (p q : ι → J) (S T : Finset J) (i : ι) :
    orthogonalExteriorPairWeight q p S T i = -orthogonalExteriorPairWeight p q S T i := by
  unfold orthogonalExteriorPairWeight
  ring

/-- Orienting the two coordinates of each plane permits either sign of
the desired weight and preserves the uniqueness of the exterior tensor.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem existsUnique_orthogonalExteriorPairWeight_signed
    (p q : ι → J) (hp : Function.Injective p) (hq : Function.Injective q) (hpq : ∀ i j, p i ≠ q j)
    (m : ι → ℤ) (hm : ∀ i, |m i| ≤ 2) :
    ∃! ST : Finset J × Finset J,
      ST.1.card = (Finset.univ.filter fun i ↦ m i ≠ 0).card ∧
      ST.2.card = (Finset.univ.filter fun i ↦ |m i| = 2).card ∧
      ∀ i, orthogonalExteriorPairWeight p q ST.1 ST.2 i = m i := by
  classical
  let P i := if m i < 0 then q i else p i
  let Q i := if m i < 0 then p i else q i
  have hP : Function.Injective P := by
    intro i j h
    by_cases hi : m i < 0 <;> by_cases hj : m j < 0
    · exact hq (by simpa only [P, if_pos hi, if_pos hj] using h)
    · exact False.elim (hpq j i (by simpa only [P, if_pos hi, if_neg hj] using h.symm))
    · exact False.elim (hpq i j (by simpa only [P, if_neg hi, if_pos hj] using h))
    · exact hp (by simpa only [P, if_neg hi, if_neg hj] using h)
  have hPQ (i j : ι) : P i ≠ Q j := by
    intro h
    by_cases hi : m i < 0 <;> by_cases hj : m j < 0
    · exact hpq j i (by simpa only [P,Q,if_pos hi,if_pos hj] using h.symm)
    · have he := hq (by simpa only [P,Q,if_pos hi,if_neg hj] using h)
      exact hj (he ▸ hi)
    · have he := hp (by simpa only [P,Q,if_neg hi,if_pos hj] using h)
      exact hi (he.symm ▸ hj)
    · exact hpq i j (by simpa only [P,Q,if_neg hi,if_neg hj] using h)
  have hw (i : ι) : |m i| = 0 ∨ |m i| = 1 ∨ |m i| = 2 := by
    have hn := abs_nonneg (m i)
    have hb := hm i
    omega
  obtain ⟨ST, hST, huniq⟩ :=
    existsUnique_orthogonalExteriorPairWeight P Q hP hPQ (fun i ↦ |m i|) hw
  have hfilter : (Finset.univ.filter fun i ↦ |m i| ≠ 0) = (Finset.univ.filter fun i ↦ m i ≠ 0) := by
    ext i
    simp
  have he (S T : Finset J) (i : ι) :
      orthogonalExteriorPairWeight P Q S T i = |m i| ↔
        orthogonalExteriorPairWeight p q S T i = m i := by
    by_cases hi : m i < 0
    · unfold orthogonalExteriorPairWeight
      simp only [P, Q, if_pos hi, abs_of_neg hi]
      omega
    · unfold orthogonalExteriorPairWeight
      simp only [P, Q, if_neg hi, abs_of_nonneg (le_of_not_gt hi)]
  rw [hfilter] at hST huniq
  exact ⟨ST, ⟨hST.1, hST.2.1, fun i ↦ (he _ _ i).mp (hST.2.2 i)⟩,
    fun UV hUV ↦ huniq UV ⟨hUV.1, hUV.2.1, fun i ↦ (he _ _ i).mpr (hUV.2.2 i)⟩⟩

end OrientedWeights

section Raising

variable {ι J : Type*} [Fintype ι] [DecidableEq J]

open scoped BigOperators

private theorem sum_coordinate_incidence_le (p : ι → J) (hp : Function.Injective p)
    (S : Finset J) :
    (∑ i, if p i ∈ S then (1 : ℤ) else 0) ≤ (S.card : ℤ) := by
  classical
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_card_of_injOn p
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) hp.injOn

private theorem sum_abs_exteriorPairWeight_le
    (p q : ι → J) (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) (S T : Finset J) :
    (∑ i, |orthogonalExteriorPairWeight p q S T i|) ≤ (S.card : ℤ) + T.card := by
  classical
  let count (U : Finset J) (i : ι) : ℤ := (if p i ∈ U then 1 else 0) + (if q i ∈ U then 1 else 0)
  have hcount (U : Finset J) : (∑ i, count U i) ≤ (U.card : ℤ) := by
    let f : ι ⊕ ι → J := Sum.elim p q
    have hf : Function.Injective f := by
      rintro (i | i) (j | j) hij
      · exact congrArg Sum.inl (hp hij)
      · exact (hpq i j hij).elim
      · exact (hpq j i hij.symm).elim
      · exact congrArg Sum.inr (hq hij)
    have h := sum_coordinate_incidence_le f hf U
    rw [Fintype.sum_sum_type] at h
    rw [show (∑ i, count U i) =
      (∑ i, if f (.inl i) ∈ U then (1 : ℤ) else 0) +
      (∑ i, if f (.inr i) ∈ U then (1 : ℤ) else 0) by
        rw [← Finset.sum_add_distrib]
        rfl]
    exact h
  calc
    (∑ i, |orthogonalExteriorPairWeight p q S T i|) ≤ ∑ i, (count S i + count T i) := by
      apply Finset.sum_le_sum
      intro i _
      unfold orthogonalExteriorPairWeight count
      split_ifs <;> decide
    _ ≤ (S.card : ℤ) + T.card := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hcount S) (hcount T)

private theorem card_abs_two_exteriorPairWeight_le
    (p q : ι → J) (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) (S T : Finset J) :
    (Finset.univ.filter fun i ↦ |orthogonalExteriorPairWeight p q S T i| = 2).card ≤
      T.card := by
  classical
  let w := orthogonalExteriorPairWeight p q S T
  let f (i : ι) := if w i = 2 then p i else q i
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have hw : |w i| = 2 := (Finset.mem_filter.mp hi).2
    change f i ∈ T
    rcases (show w i = 2 ∨ w i = -2 by
      by_cases h : 0 ≤ w i
      · exact Or.inl ((abs_of_nonneg h).symm.trans hw)
      · rw [abs_of_neg (lt_of_not_ge h)] at hw
        exact Or.inr (by omega)) with h | h
    · simpa only [f, if_pos h] using (orthogonalExteriorPairWeight_two p q S T i h).2.2.1
    · have h' : orthogonalExteriorPairWeight q p S T i = 2 := by
        rw [orthogonalExteriorPairWeight_swap, show orthogonalExteriorPairWeight p q S T i =
          -2 from h]
        decide
      simpa only [f, if_neg (show w i ≠ 2 by omega)] using
        (orthogonalExteriorPairWeight_two q p S T i h').2.2.1
  · intro i _ j _ hij
    dsimp only [f] at hij
    split_ifs at hij with hi hj
    · exact hp hij
    · exact (hpq i j hij).elim
    · exact (hpq j i hij.symm).elim
    · exact hq hij

/-- In the two exterior degrees associated to an integral weight of
absolute coordinates at most two, increasing a nonnegative coordinate
by one cannot occur if all other changed coordinates have no larger
absolute value than that coordinate.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem orthogonalExteriorPairWeight_ne_of_positive_shift
    (p q : ι → J) (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) (m d : ι → ℤ) (hm : ∀ i, |m i| ≤ 2)
    (i : ι) (hi : d i = 1) (hdom : ∀ j, d j ≠ 0 → |m j| ≤ m i)
    (S T : Finset J)
    (hS : S.card = (Finset.univ.filter fun j ↦ m j ≠ 0).card)
    (hT : T.card = (Finset.univ.filter fun j ↦ |m j| = 2).card) :
    ¬ ∀ j, orthogonalExteriorPairWeight p q S T j = m j + d j := by
  classical
  intro he
  have hmi := hdom i (by omega)
  have hm₀ := abs_nonneg (m i)
  have hm₂ := le_trans (le_abs_self (m i)) (hm i)
  have hcases : m i = 0 ∨ m i = 1 ∨ m i = 2 := by omega
  rcases hcases with h | h | h
  · have hsum (j : ι) : |m j| = (if m j ≠ 0 then 1 else 0) +
        (if |m j| = 2 then 1 else 0) := by
      have hj := hm j
      have hj₀ := abs_nonneg (m j)
      have hjz : |m j| = 0 ↔ m j = 0 := abs_eq_zero
      split_ifs <;> omega
    have htotal : (∑ j, |m j|) = (S.card : ℤ) + T.card := by
      calc
        (∑ j, |m j|) = ∑ j, ((if m j ≠ 0 then (1 : ℤ) else 0) +
            (if |m j| = 2 then 1 else 0)) := Finset.sum_congr rfl fun j _ ↦ hsum j
        _ = (S.card : ℤ) + T.card := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, hS, hT]
    have hlt : (∑ j, |m j|) < ∑ j, |orthogonalExteriorPairWeight p q S T j| := by
      apply Finset.sum_lt_sum
      · intro j _
        rw [he]
        by_cases hj : d j = 0
        · rw [hj, add_zero]
        · have hj' := hdom j hj
          rw [h] at hj'
          exact hj'.trans (abs_nonneg _)
      · exact ⟨i, Finset.mem_univ i, by simp only [he, h, hi, zero_add, abs_zero, abs_one,
          zero_lt_one]⟩
    exact (not_lt_of_ge (sum_abs_exteriorPairWeight_le p q hp hq hpq S T))
      (htotal ▸ hlt)
  · have hcap := card_abs_two_exteriorPairWeight_le p q hp hq hpq S T
    have hsub : (Finset.univ.filter fun j ↦ |m j| = 2) ⊂
        (Finset.univ.filter fun j ↦ |orthogonalExteriorPairWeight p q S T j| = 2) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro j hj
        have hz := (Finset.mem_filter.mp hj).2
        have hd : d j = 0 := by
          by_contra hne
          have := hdom j hne
          omega
        simp [he, hd, hz]
      · intro hh
        have hz : i ∈ (Finset.univ.filter fun j ↦ |m j| = 2) := by
          rw [hh]
          simp [he, h, hi]
        simp [h] at hz
    have hlt := Finset.card_lt_card hsub
    omega
  · have hbad := he i
    rw [h, hi] at hbad
    unfold orthogonalExteriorPairWeight at hbad
    split_ifs at hbad <;> norm_num at hbad

end Raising

section WeightLine

variable {ι J V : Type*} [Fintype ι] [DecidableEq J]
  [AddCommGroup V] [Module ℂ V]

/-- If the simultaneous diagonal weights of an exterior tensor basis
are the coordinate incidence weights, the specified weight space is
a line in the two prescribed exterior degrees.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_orthogonalExteriorPairWeight_line
    (p q : ι → J) (hp : Function.Injective p) (hq : Function.Injective q) (hpq : ∀ i j, p i ≠ q j)
    (m : ι → ℤ) (hm : ∀ i, |m i| ≤ 2)
    (r s : ℕ) (hr : r = (Finset.univ.filter fun i ↦ m i ≠ 0).card)
    (hs : s = (Finset.univ.filter fun i ↦ |m i| = 2).card)
    (b : Basis (powersetCard J r × powersetCard J s) ℂ V)
    (D : ι → Module.End ℂ V)
    (hD : ∀ i ST, D i (b ST) = (orthogonalExteriorPairWeight p q ST.1.val ST.2.val i : ℂ) • b ST) :
    ∃ ST : powersetCard J r × powersetCard J s,
      b ST ≠ 0 ∧ (∀ i, D i (b ST) = (m i : ℂ) • b ST) ∧
      ∀ v, (∀ i, D i v = (m i : ℂ) • v) → v ∈ ℂ ∙ b ST := by
  classical
  obtain ⟨⟨S,T⟩, ⟨hSc,hTc,hST⟩, huniq⟩ :=
    existsUnique_orthogonalExteriorPairWeight_signed p q hp hq hpq m hm
  let ST : powersetCard J r × powersetCard J s := ⟨⟨S,hSc.trans hr.symm⟩,⟨T,hTc.trans hs.symm⟩⟩
  refine ⟨ST, b.ne_zero ST, fun i ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hD]
    exact congrArg (fun c : ℤ ↦ (c : ℂ) • b ST) (hST i)
  have hzero (UV : powersetCard J r × powersetCard J s) (hne : UV ≠ ST) : b.repr v UV = 0 := by
    by_contra hn
    have hc (i : ι) : orthogonalExteriorPairWeight p q UV.1.val UV.2.val i = m i := by
      let c : ℂ := (orthogonalExteriorPairWeight p q UV.1.val UV.2.val i : ℂ)
      have hcoord : (b.coord UV).comp (D i) = c • b.coord UV := by
        apply b.ext
        intro XY
        rw [LinearMap.comp_apply, hD, map_smul, LinearMap.smul_apply]
        by_cases he : XY = UV
        · subst XY
          rfl
        · have hz : b.coord UV (b XY) = 0 := by simp [Basis.coord_apply, he]
          rw [hz, smul_zero, smul_zero]
      have h := congrArg (b.coord UV) (hv i)
      change ((b.coord UV).comp (D i)) v = _ at h
      rw [hcoord, LinearMap.smul_apply, map_smul] at h
      exact Int.cast_injective (mul_right_cancel₀ hn h)
    have he := huniq (UV.1.val, UV.2.val)
      ⟨(powersetCard.card_eq UV.1).trans hr, (powersetCard.card_eq UV.2).trans hs, hc⟩
    exact hne (Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he)))
  apply Submodule.mem_span_singleton.mpr
  refine ⟨b.repr v ST, ?_⟩
  apply b.repr.injective
  apply Finsupp.ext
  intro UV
  rw [map_smul, Basis.repr_self, Finsupp.smul_apply]
  by_cases he : UV = ST
  · rw [he, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [Finsupp.single_eq_of_ne he, smul_zero, hzero UV he]

end WeightLine

end Langlands.RealCoveringGroups
