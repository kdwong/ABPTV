import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowPolytabloids
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Support
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Tactic.LinearCombination

/-!
# The three-coordinate sign condition for symmetric groups

A vector alternating under a maximal collection of disjoint transpositions
has nonzero average under the stabilizer of the set of second endpoints.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

open Equiv

/-- No three distinct coordinates support a simultaneous negative eigenvector
of the transpositions exchanging the first coordinate with each of the other two. -/
def ExcludesTripleSign (ρ : Representation ℂ (Perm ι) V) : Prop :=
  ∀ ⦃a b c : ι⦄, a ≠ b → a ≠ c → b ≠ c → ∀ ⦃v : V⦄,
    ρ (swap a b) v = -v → ρ (swap a c) v = -v → v = 0

variable {ρ : Representation ℂ (Perm ι) V}

omit [DecidableEq ι] in
private theorem perm_rep_mul (p q : Perm ι) (v : V) :
    ρ (p * q) v = ρ p (ρ q v) := by rw [map_mul, Module.End.mul_apply]

private theorem swap_conjugate_mul (p : Perm ι) (a b : ι) :
    p * swap a b = swap (p a) (p b) * p :=
  mul_swap_eq_swap_mul p a b

/-- On the negative eigenspace of one transposition, the sum of the two
other transpositions on the same triple acts by the identity. -/
theorem ExcludesTripleSign.swap_add_swap (h : ExcludesTripleSign ρ)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {v : V} (hv : ρ (swap a b) v = -v) :
    ρ (swap a c) v + ρ (swap b c) v = v := by
  let s := swap a b
  let t := swap a c
  let r := swap b c
  have hs : s * t = r * s := by
    dsimp [s, t, r]
    rw [swap_conjugate_mul, swap_apply_left, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hr : s * r = t * s := by
    dsimp [s, t, r]
    rw [swap_conjugate_mul, swap_apply_right, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have ht : t * r = r * s := by
    dsimp [s, t, r]
    rw [swap_conjugate_mul, swap_apply_of_ne_of_ne hab.symm hbc, swap_apply_right, swap_comm b a]
    exact hs
  have hss : t * t = 1 := swap_mul_self a c
  let w := v - (ρ t v + ρ r v)
  have hw₁ : ρ s w = -w := by
    dsimp [w]
    rw [map_sub, map_add, ← perm_rep_mul, ← perm_rep_mul, hs, hr,
      perm_rep_mul, perm_rep_mul, show ρ s v = -v from hv, map_neg, map_neg]
    abel
  have hw₂ : ρ t w = -w := by
    dsimp [w]
    rw [map_sub, map_add, ← perm_rep_mul, ← perm_rep_mul, hss, ht,
      perm_rep_mul, show ρ s v = -v from hv, map_neg, map_one, Module.End.one_apply]
    abel
  exact (sub_eq_zero.mp (h hab hac hbc hw₁ hw₂)).symm

/-- Interchanging the two pairs of a vector alternating in disjoint pairs
fixes that vector. -/
theorem ExcludesTripleSign.swap_pairs (h : ExcludesTripleSign ρ)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {v : V} (hv : ρ (swap a b) v = -v) (hw : ρ (swap c d) v = -v) :
    ρ (swap a c * swap b d) v = v := by
  have h₁ := h.swap_add_swap hab hac hbc hv
  have h₂ := h.swap_add_swap hcd hbc.symm hbd.symm hw
  rw [swap_comm c b, swap_comm d b] at h₂
  have he : ρ (swap a c) v = ρ (swap b d) v := by
    exact add_left_cancel ((add_comm _ _).trans (h₁.trans h₂.symm))
  rw [perm_rep_mul, ← he, ← perm_rep_mul, swap_mul_self, map_one, Module.End.one_apply]


section Averaging

variable [Fintype ι]

/-- A nonzero vector admits a linear functional positive on that vector and
alternating for every transposition under which the vector alternates. -/
private theorem exists_alternating_functional {v : V} (hv : v ≠ 0) :
    ∃ L : V →ₗ[ℂ] ℂ, 0 < (L v).re ∧
      ∀ a b : ι, ρ (swap a b) v = -v → ∀ w : V, L (ρ (swap a b) w) = -L w := by
  classical
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let L : V →ₗ[ℂ] ℂ :=
    ∑ p : Perm ι, (starRingEnd ℂ (f (ρ p v))) • (f.comp (ρ p))
  have hL (w : V) :
      L w = ∑ p : Perm ι, starRingEnd ℂ (f (ρ p v)) * f (ρ p w) := by
    simp [L]
  refine ⟨L, ?_, ?_⟩
  · rw [hL]
    simp only [← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re]
    apply Finset.sum_pos' (fun p _ ↦ Complex.normSq_nonneg _)
    refine ⟨1, Finset.mem_univ _, ?_⟩
    simp [hf]
  · intro a b hab w
    rw [hL, hL, ← Equiv.sum_comp (Equiv.mulRight (swap a b))
      (fun p ↦ starRingEnd ℂ (f (ρ p v)) * f (ρ p w)), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    change starRingEnd ℂ (f (ρ p v)) * f (ρ p (ρ (swap a b) w)) =
      -(starRingEnd ℂ (f (ρ (p * swap a b) v)) * f (ρ (p * swap a b) w))
    simp only [perm_rep_mul, hab, map_neg, neg_mul, neg_neg]

omit [Fintype ι] in
private theorem positive_swap_coefficient (h : ExcludesTripleSign ρ)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {w : V} (hw : ρ (swap a b) w = -w)
    (L : V →ₗ[ℂ] ℂ) (hL : ∀ z, L (ρ (swap a b) z) = -L z) :
    L (ρ (swap a c) w) = L w / 2 := by
  have he : swap a b * swap a c = swap b c * swap a b := by
    rw [swap_conjugate_mul, swap_apply_left, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have he' := congrArg (fun p ↦ L (ρ p w)) he
  simp only [perm_rep_mul, hL, hw, map_neg, neg_inj] at he'
  have hsum := congrArg L (h.swap_add_swap hab hac hbc hw)
  rw [map_add, ← he'] at hsum
  linear_combination hsum / 2

end Averaging



section DisjointPairs

variable [Fintype ι]

private abbrev AlternatingPairs (ρ : Representation ℂ (Perm ι) V) (k : ℕ) :=
  ∃ p : Fin k × Bool ↪ ι, ∃ v : V, v ≠ 0 ∧ ∀ j, ρ (swap (p (j, false)) (p (j, true))) v = -v

private theorem maximal_alternatingPairs [Nontrivial V] :
    ∃ k, ∃ p : Fin k × Bool ↪ ι, ∃ v : V, v ≠ 0 ∧
      (∀ j, ρ (swap (p (j, false)) (p (j, true))) v = -v) ∧ ¬ AlternatingPairs ρ (k + 1) := by
  classical
  let k := Nat.findGreatest (AlternatingPairs ρ) (Fintype.card ι)
  have hzero : AlternatingPairs ρ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨⟨fun j ↦ Fin.elim0 j.1, fun j ↦ Fin.elim0 j.1⟩, v, hv, fun j ↦ Fin.elim0 j⟩
  obtain ⟨p, v, hv, hp⟩ := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨k, p, v, hv, hp, fun he ↦ ?_⟩
  have hc : k + 1 ≤ Fintype.card ι := by
    obtain ⟨q, _, _, _⟩ := he
    have hc := Fintype.card_le_of_injective q q.injective
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
    omega
  exact Nat.not_succ_le_self k (Nat.le_findGreatest hc he)

omit [Fintype ι] in
private theorem disjointSwap_fixed_of_maximal {k : ℕ} (p : Fin k × Bool ↪ ι)
    {v : V} (hv : ∀ j, ρ (swap (p (j, false)) (p (j, true))) v = -v)
    (hmax : ¬ AlternatingPairs ρ (k + 1))
    {a b : ι} (hab : a ≠ b) (ha : a ∉ Set.range p) (hb : b ∉ Set.range p) :
    ρ (swap a b) v = v := by
  by_contra h
  let q : Fin (k + 1) × Bool → ι := fun j ↦
    Fin.cases (if j.2 then b else a) (fun i ↦ p (i, j.2)) j.1
  have hq : Function.Injective q := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        cases x <;> cases y <;> simp_all [q]
      | succ j =>
        cases x
        · exact (ha ⟨(j, y), hij.symm⟩).elim
        · exact (hb ⟨(j, y), hij.symm⟩).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        cases y
        · exact (ha ⟨(i, x), hij⟩).elim
        · exact (hb ⟨(i, x), hij⟩).elim
      | succ j =>
        have he : (i, x) = (j, y) := p.injective hij
        cases he
        rfl
  let w := ρ (swap a b) v - v
  refine hmax ⟨⟨q, hq⟩, w, sub_ne_zero.mpr h, fun i ↦ ?_⟩
  cases i using Fin.cases with
  | zero =>
    change ρ (swap a b) w = -w
    dsimp [w]
    rw [map_sub, ← perm_rep_mul, swap_mul_self, map_one, Module.End.one_apply, neg_sub]
  | succ i =>
    let t := swap (p (i, false)) (p (i, true))
    change ρ t w = -w
    have hc : t * swap a b = swap a b * t := by
      dsimp [t]
      rw [swap_conjugate_mul, swap_apply_of_ne_of_ne (fun he ↦ ha ⟨_, he.symm⟩)
        (fun he ↦ ha ⟨_, he.symm⟩), swap_apply_of_ne_of_ne (fun he ↦ hb ⟨_, he.symm⟩)
        (fun he ↦ hb ⟨_, he.symm⟩)]
    dsimp [w]
    rw [map_sub, ← perm_rep_mul, hc, perm_rep_mul, show ρ t v = -v from hv i, map_neg, neg_sub]
    abel

private theorem swap_mul_support_ssubset (g : Perm ι) (i : ι) (hi : g i ≠ i) :
    (swap i (g i) * g).support ⊂ g.support := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun j hj ↦ Perm.mem_support.mpr
    (Perm.ne_and_ne_of_swap_mul_apply_ne_self (Perm.mem_support.mp hj)).1, ?_⟩
  intro he
  have hm := Perm.mem_support.mpr hi
  rw [← he, Perm.mem_support] at hm
  exact hm (swap_apply_right i (g i))

private theorem permutation_fixed_of_fixed_pairs {k : ℕ} (p : Fin k × Bool ↪ ι)
    {v : V} (hv : ∀ j, ρ (swap (p (j, false)) (p (j, true))) v = -v)
    (hmax : ¬ AlternatingPairs ρ (k + 1))
    (g : Perm ι) (hg : ∀ j, g (p j) = p j) : ρ g v = v := by
  generalize hn : g.support.card = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases h : g = 1
    · simp [h]
    obtain ⟨i, hi⟩ : ∃ i, g i ≠ i := by
      by_contra! he
      exact h (Perm.ext he)
    have h₁ : i ∉ Set.range p := by rintro ⟨j, rfl⟩; exact hi (hg j)
    have h₂ : g i ∉ Set.range p := by
      rintro ⟨j, hj⟩
      have he := g.injective (hj.symm.trans (hg j).symm)
      exact h₁ ⟨j, he.symm⟩
    have h₃ : g⁻¹ i ∉ Set.range p := by
      rintro ⟨j, hj⟩
      have he : g (p j) = i := by rw [hj]; exact g.apply_symm_apply i
      exact h₁ ⟨j, (hg j).symm.trans he⟩
    let q := swap i (g i) * g
    have hq : ∀ j, q (p j) = p j := by
      intro j
      change swap i (g i) (g (p j)) = p j
      rw [hg, swap_apply_of_ne_of_ne (fun he ↦ h₁ ⟨j, he⟩) (fun he ↦ h₂ ⟨j, he⟩)]
    have hqcard : q.support.card < n := hn ▸ Finset.card_lt_card (swap_mul_support_ssubset g i hi)
    have he : g * swap i (g⁻¹ i) = q := by
      rw [swap_conjugate_mul, show g (g⁻¹ i) = i from g.apply_symm_apply i, swap_comm (g i) i]
    have hne : i ≠ g⁻¹ i := fun e ↦ hi ((congrArg g e).trans (g.apply_symm_apply i))
    have hs := disjointSwap_fixed_of_maximal p hv hmax hne h₁ h₃
    calc
      ρ g v = ρ g (ρ (swap i (g⁻¹ i)) v) := by rw [hs]
      _ = ρ q v := by rw [← perm_rep_mul, he]
      _ = v := ih _ hqcard q hq rfl
end DisjointPairs



section Stabilizer

variable [Fintype ι]

private theorem positive_of_fix_secondEndpoints (h : ExcludesTripleSign ρ)
    {k : ℕ} (p : Fin k × Bool ↪ ι) {v : V}
    (hv : ∀ j, ρ (swap (p (j, false)) (p (j, true))) v = -v)
    (hmax : ¬ AlternatingPairs ρ (k + 1))
    (L : V →ₗ[ℂ] ℂ) (hL : 0 < (L v).re)
    (hneg : ∀ j w, L (ρ (swap (p (j, false)) (p (j, true))) w) = -L w)
    (g : Perm ι) (hg : ∀ j, g (p (j, true)) = p (j, true)) :
    0 < (L (ρ g v)).re := by
  generalize hn : g.support.card = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases he : ∀ j, g (p (j, false)) = p (j, false)
    · have hfix : ∀ j, g (p j) = p j := by
        rintro ⟨j, b⟩
        cases b
        · exact he j
        · exact hg j
      rwa [permutation_fixed_of_fixed_pairs p hv hmax g hfix]
    push Not at he
    obtain ⟨j, hj⟩ := he
    let a := p (j, false)
    let b := p (j, true)
    let x := g a
    have hab : a ≠ b := fun he ↦ by simpa using congrArg Prod.snd (p.injective he)
    have hax : a ≠ x := hj.symm
    have hbx : b ≠ x := fun he ↦ hab (g.injective (he.symm.trans (hg j).symm))
    let q := swap a x * g
    have hq (i : Fin k) : q (p (i, true)) = p (i, true) := by
      change swap a x (g (p (i, true))) = p (i, true)
      rw [hg, swap_apply_of_ne_of_ne]
      · intro he
        have := congrArg Prod.snd (p.injective he)
        simp at this
      · intro he
        have := g.injective ((hg i).trans he)
        have := congrArg Prod.snd (p.injective this)
        simp at this
    have hqa : q a = a := swap_apply_right a x
    have hqs : swap a b * q = q * swap a b := by
      rw [swap_conjugate_mul, hqa, hq j]
    have hw : ρ (swap a b) (ρ q v) = -(ρ q v) := by
      rw [← perm_rep_mul, hqs, perm_rep_mul, hv j, map_neg]
    have hqpos := ih q.support.card (hn ▸ Finset.card_lt_card (swap_mul_support_ssubset g a hj))
      q hq rfl
    have hgq : swap a x * q = g := by simp [q, ← mul_assoc, swap_mul_self]
    rw [← hgq, perm_rep_mul, positive_swap_coefficient h hab hax hbx hw L (hneg j)]
    simpa [div_eq_mul_inv, Complex.mul_re] using (half_pos hqpos)

private theorem positive_of_preserve_secondEndpoints (h : ExcludesTripleSign ρ)
    {k : ℕ} (p : Fin k × Bool ↪ ι) {v : V}
    (hv : ∀ j, ρ (swap (p (j, false)) (p (j, true))) v = -v)
    (hmax : ¬ AlternatingPairs ρ (k + 1))
    (L : V →ₗ[ℂ] ℂ) (hL : 0 < (L v).re)
    (hneg : ∀ j w, L (ρ (swap (p (j, false)) (p (j, true))) w) = -L w)
    (g : Perm ι) (hg : ∀ i, ∃ j, g (p (i, true)) = p (j, true)) :
    0 < (L (ρ g v)).re := by
  let moved (q : Perm ι) := Finset.univ.filter (fun j ↦ q (p (j, true)) ≠ p (j, true))
  generalize hn : (moved g).card = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases he : ∀ j, g (p (j, true)) = p (j, true)
    · exact positive_of_fix_secondEndpoints h p hv hmax L hL hneg g he
    push Not at he
    obtain ⟨i, hi⟩ := he
    obtain ⟨j, hj⟩ := hg i
    have hij : i ≠ j := fun he ↦ hi (he ▸ hj)
    let r := swap (p (i, true)) (p (j, true)) * swap (p (i, false)) (p (j, false))
    have hr : ρ r v = v := by
      refine h.swap_pairs ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro e; have := congrArg Prod.snd (p.injective e); simp at this
      · exact fun e ↦ hij (congrArg Prod.fst (p.injective e))
      · intro e; have := congrArg Prod.snd (p.injective e); simp at this
      · exact fun e ↦ hij (congrArg Prod.fst (p.injective e))
      · intro e; have := congrArg Prod.snd (p.injective e); simp at this
      · simpa only [swap_comm] using hv i
      · simpa only [swap_comm] using hv j
    have hrt (l : Fin k) : r (p (l, true)) = p (swap i j l, true) := by
      have h₁ : p (l, true) ≠ p (i, false) := fun e ↦ by
        have := congrArg Prod.snd (p.injective e)
        simp at this
      have h₂ : p (l, true) ≠ p (j, false) := fun e ↦ by
        have := congrArg Prod.snd (p.injective e)
        simp at this
      change swap (p (i, true)) (p (j, true))
        (swap (p (i, false)) (p (j, false)) (p (l, true))) = _
      rw [swap_apply_of_ne_of_ne h₁ h₂]
      simp only [swap_apply_def, p.injective.eq_iff, Prod.mk.injEq, and_true]
      split_ifs <;> rfl
    let q := g * r
    have hq (l : Fin k) : ∃ m, q (p (l, true)) = p (m, true) := by
      change ∃ m, g (r (p (l, true))) = p (m, true)
      rw [hrt]
      exact hg _
    have hji : g (p (j, true)) ≠ p (j, true) := fun e ↦
      hij (congrArg Prod.fst (p.injective (g.injective (hj.trans e.symm))))
    have hcard : (moved q).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro l
        simp only [moved, Finset.mem_filter, Finset.mem_univ, true_and]
        contrapose!
        intro hl
        have hli : l ≠ i := fun e ↦ hi (e ▸ hl)
        have hlj : l ≠ j := fun e ↦ hji (e ▸ hl)
        change g (r (p (l, true))) = p (l, true)
        rw [hrt, swap_apply_of_ne_of_ne hli hlj, hl]
      · intro e
        have hiq : j ∈ moved g := by simp [moved, hji]
        rw [← e] at hiq
        apply (Finset.mem_filter.mp hiq).2
        change g (r (p (j, true))) = p (j, true)
        rw [hrt, swap_apply_right, hj]
    have hp := ih _ hcard q hq rfl
    rwa [show q = g * r from rfl, perm_rep_mul, hr] at hp

end Stabilizer



section SymmetricGroup

open scoped Pointwise
open Set

variable [Fintype ι]

omit [Fintype ι] in
private theorem smul_finset_perm (g : Perm ι) (B : Finset ι) :
    g • B = B.map g.toEmbedding := by
  rw [Finset.map_eq_image]
  rfl

private theorem exists_subset_intertwiningMap (h : ExcludesTripleSign ρ) [Nontrivial V] :
    ∃ k, ∃ p : Fin k × Bool ↪ ι, ∃ v : V, v ≠ 0 ∧
      (∀ j, ρ (swap (p (j, false)) (p (j, true))) v = -v) ∧
      ∃ f : ρ.IntertwiningMap (unsignedSubsetRepresentation k), f v ≠ 0 := by
  classical
  obtain ⟨k, p, v, hv, hpair, hmax⟩ := maximal_alternatingPairs (ρ := ρ)
  obtain ⟨L, hL, hneg⟩ := exists_alternating_functional (ρ := ρ) hv
  let B : powersetCard ι k :=
    ⟨Finset.univ.map ⟨fun j : Fin k ↦ p (j, true),
      fun _ _ e ↦ congrArg Prod.fst (p.injective e)⟩, by simp⟩
  have hB (x : ι) : x ∈ B.1 ↔ ∃ j : Fin k, p (j, true) = x := by
    simp only [B, Finset.mem_map, Finset.mem_univ, true_and]
    rfl
  let H := MulAction.stabilizer (Perm ι) B.1
  let : Fintype H := Fintype.ofFinite H
  let L' : V →ₗ[ℂ] ℂ := ∑ g : H, L.comp (ρ g)
  have hL' (w : V) : L' w = ∑ g : H, L (ρ g w) := by simp [L']
  have hpos : 0 < (L' v).re := by
    rw [hL', Complex.re_sum]
    apply Finset.sum_pos
    · intro g _
      apply positive_of_preserve_secondEndpoints h p hpair hmax L hL
        (fun j ↦ hneg (p (j, false)) (p (j, true)) (hpair j))
      intro i
      have hg := MulAction.mem_stabilizer_iff.mp g.2
      have hi := Finset.smul_mem_smul_finset_iff (g : Perm ι) (b := p (i, true)) (s := B.1)
      rw [hg] at hi
      obtain ⟨j, hj⟩ := (hB _).mp (hi.mpr ((hB _).mpr ⟨i, rfl⟩))
      exact ⟨j, hj.symm⟩
    · exact Finset.univ_nonempty
  have hinv (g : H) (w : V) : L' (ρ g w) = L' w := by
    simp only [hL', ← perm_rep_mul]
    exact Equiv.sum_comp (Equiv.mulRight g) (fun a : H ↦ L (ρ a w))
  have htrans (T : powersetCard ι k) : ∃ g : Perm ι, g • B.1 = T.1 := by
    obtain ⟨g, hg⟩ := Perm.exists_map_finset_eq B.1 T.1 (B.2.trans T.2.symm)
    exact ⟨g, (smul_finset_perm g _).trans hg⟩
  choose σ hσ using htrans
  have hind (g₁ g₂ : Perm ι) (hg : g₁ • B.1 = g₂ • B.1) (w : V) :
      L' (ρ g₁⁻¹ w) = L' (ρ g₂⁻¹ w) := by
    have hg' : g₁⁻¹ * g₂ ∈ H := by
      apply MulAction.mem_stabilizer_iff.mpr
      rw [mul_smul, ← hg, inv_smul_smul]
    have he := hinv ⟨g₁⁻¹ * g₂, hg'⟩ (ρ g₂⁻¹ w)
    rwa [← perm_rep_mul, mul_inv_cancel_right] at he
  let f : ρ.IntertwiningMap (unsignedSubsetRepresentation k) :=
    { toLinearMap :=
        { toFun := fun w T ↦ L' (ρ (σ T)⁻¹ w)
          map_add' := fun x y ↦ by ext T; simp
          map_smul' := fun r w ↦ by ext T; simp }
      isIntertwining' := fun g ↦ by
        ext w T
        let U := powersetCard.map k g.symm.toEmbedding T
        change L' (ρ (σ T)⁻¹ (ρ g w)) = L' (ρ (σ U)⁻¹ w)
        rw [← perm_rep_mul, show (σ T)⁻¹ * g = (g⁻¹ * σ T)⁻¹ by simp]
        apply hind
        rw [mul_smul, hσ, hσ, smul_finset_perm]
        rfl }
  refine ⟨k, p, v, hv, hpair, f, fun he ↦ ?_⟩
  have hf := congrFun he B
  change L' (ρ (σ B)⁻¹ v) = 0 at hf
  rw [hind (σ B) 1 (by rw [hσ, one_smul]) v, inv_one, map_one, Module.End.one_apply] at hf
  exact (ne_of_gt hpos) (congrArg Complex.re hf)

omit [Fintype ι] in
private theorem subset_eq_zero_of_alternatingPairs {j k : ℕ} (hjk : j < k)
    (p : Fin k × Bool ↪ ι) (f : powersetCard ι j → ℂ)
    (hf : ∀ i, unsignedSubsetRepresentation j (swap (p (i, false)) (p (i, true))) f = -f) :
    f = 0 := by
  classical
  funext T
  have he : ∃ i : Fin k, p (i, false) ∉ T.1 ∧ p (i, true) ∉ T.1 := by
    by_contra! h
    let e : Fin k → ι := fun i ↦ if p (i, false) ∈ T.1 then p (i, false) else p (i, true)
    have he (i : Fin k) : e i ∈ T.1 := by
      dsimp [e]
      split_ifs with hi
      · exact hi
      · exact h i hi
    let e' : Fin k → {x // x ∈ T.1} := fun i ↦ ⟨e i, he i⟩
    have he' : Function.Injective e' := by
      intro a b hab
      have eq : e a = e b := congrArg Subtype.val hab
      dsimp [e] at eq
      split_ifs at eq <;> exact congrArg Prod.fst (p.injective eq)
    have := Fintype.card_le_of_injective e' he'
    simp only [Fintype.card_fin, Fintype.card_coe] at this
    have hc : T.1.card = j := T.2
    omega
  obtain ⟨i, h₁, h₂⟩ := he
  let s := swap (p (i, false)) (p (i, true))
  have hs : powersetCard.map j s.symm.toEmbedding T = T := by
    apply Subtype.ext
    change T.1.map s.symm.toEmbedding = T.1
    apply Finset.map_eq_of_subset
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    change swap (p (i, false)) (p (i, true)) x ∈ T.1
    have ha : x ≠ p (i, false) := fun e ↦ h₁ (e ▸ hx)
    have hb : x ≠ p (i, true) := fun e ↦ h₂ (e ▸ hx)
    rwa [swap_apply_of_ne_of_ne ha hb]
  have hval := congrFun (hf i) T
  change f (powersetCard.map j s.symm.toEmbedding T) = -f T at hval
  rw [hs] at hval
  change f T = 0
  linear_combination hval / 2

/-- An irreducible complex representation of a symmetric group that excludes
three-coordinate sign is trivial or a two-row Specht representation.
The latter is realized as the kernel of subset deletion.

Blueprint: unitary_shimura.petite_symmetric_group
-/
theorem ExcludesTripleSign.trivial_or_twoRow (h : ExcludesTripleSign ρ)
    [Representation.IsIrreducible ρ] :
    Nonempty (ρ.Equiv (Representation.trivial ℂ (Perm ι) ℂ)) ∨
      ∃ j, 2 * (j + 1) ≤ Fintype.card ι ∧
        Nonempty (ρ.Equiv (twoRowDeletionKernel (ι := ι) j).toRepresentation) := by
  classical
  let : Nontrivial V := by
    by_contra! hn
    let : Subsingleton V := hn
    exact bot_ne_top (Subrepresentation.toSubmodule_injective
      (Subsingleton.elim (⊥ : Submodule ℂ V) ⊤) : (⊥ : Subrepresentation ρ) = ⊤)
  obtain ⟨k, p, v, hv, hpair, f, hf⟩ := exists_subset_intertwiningMap h
  cases k with
  | zero =>
    left
    let T : powersetCard ι 0 := ⟨∅, by simp⟩
    have hT (S : powersetCard ι 0) : S = T := Subtype.ext (Finset.card_eq_zero.mp S.2)
    let F : ρ.IntertwiningMap (Representation.trivial ℂ (Perm ι) ℂ) :=
      { toLinearMap := (LinearMap.proj T).comp f.toLinearMap
        isIntertwining' := fun g ↦ by
          ext w
          change f (ρ g w) T = f w T
          rw [f.isIntertwining]
          exact congrArg (f w) (hT _) }
    have hF : F ≠ 0 := by
      intro he
      apply hf
      funext S
      rw [hT S]
      exact DFunLike.congr_fun he v
    have hFv : F v ≠ 0 := by
      intro he
      apply hf
      funext S
      rw [hT S]
      exact he
    refine ⟨F.ofBijective
      ⟨(Representation.IsIrreducible.injective_or_eq_zero F).resolve_right hF, ?_⟩⟩
    intro z
    refine ⟨(z / F v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hFv]
  | succ j =>
    right
    have hc := Fintype.card_le_of_injective p p.injective
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
    have hcard : 2 * (j + 1) ≤ Fintype.card ι := by omega
    let D : (unsignedSubsetRepresentation (ι := ι) (j + 1)).IntertwiningMap
        (unsignedSubsetRepresentation j) :=
      { toLinearMap := subsetDeletion j
        isIntertwining' := fun g ↦ LinearMap.ext fun w ↦ subsetDeletion_precomp_perm j g.symm w }
    have hzero : D.comp f = 0 := by
      apply (Representation.IsIrreducible.injective_or_eq_zero (D.comp f)).resolve_left
      intro hinj
      apply hv
      apply hinj
      change D.comp f v = D.comp f 0
      rw [map_zero]
      apply subset_eq_zero_of_alternatingPairs (Nat.lt_succ_self j) p
      intro i
      rw [← (D.comp f).isIntertwining, hpair, map_neg]
    let F : ρ.IntertwiningMap (twoRowDeletionKernel (ι := ι) j).toRepresentation :=
      { toLinearMap := f.toLinearMap.codRestrict _ (fun w ↦ DFunLike.congr_fun hzero w)
        isIntertwining' := fun g ↦ LinearMap.ext fun w ↦
          Subtype.ext (DFunLike.congr_fun (f.isIntertwining' g) w) }
    have hF : F ≠ 0 := fun he ↦ hf (congrArg Subtype.val (DFunLike.congr_fun he v))
    let := twoRowDeletionKernel_irreducible hcard
    exact ⟨j, hcard,
      ⟨F.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero F).resolve_right hF)⟩⟩

end SymmetricGroup


end Langlands.RealCoveringGroups
