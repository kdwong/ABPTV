import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicStrings
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.Linarith

/-! # Minimal galleries in finite real hyperplane arrangements -/

noncomputable section

open Filter
open scoped Topology

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A] [Module ℝ A]
  (α : ι → Module.Dual ℝ A) (hα : Function.Injective α) (p : A) (hp : ∀ i, α i p = 1)

private theorem near_zero (x z : ℝ) (hx : x ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t * z ≠ 0 ∧ (x + t * z < 0 ↔ x < 0) := by
  have hc : Continuous (fun t : ℝ ↦ x + t * z) := by fun_prop
  have hl : Tendsto (fun t : ℝ ↦ x + t * z) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  rcases lt_or_gt_of_ne hx with h | h
  · exact (hl.eventually (gt_mem_nhds h)).mono fun _ ht ↦ ⟨ht.ne, iff_of_true ht h⟩
  · exact (hl.eventually (lt_mem_nhds h)).mono fun _ ht ↦ ⟨ht.ne', iff_of_false ht.not_gt h.not_gt⟩

include hα in
private theorem perturb (x : A) (hx : ∀ i, α i x ≠ 0) :
    ∃ y, (∀ i, α i y < 0 ↔ α i x < 0) ∧ Function.Injective (fun i ↦ α i y) := by
  let J := {u : ι × ι // u.1 ≠ u.2}
  have hn (u : J) : ∃ z : A, (α u.val.1 - α u.val.2) z ≠ 0 := by
    by_contra! h
    exact u.property (hα (LinearMap.ext fun z ↦ sub_eq_zero.mp (h z)))
  obtain ⟨z, hz⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun u : J ↦ α u.val.1 - α u.val.2) hn
  have hs : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i, α i (x + t • z) < 0 ↔ α i x < 0 := by
    apply eventually_all.mpr
    intro i
    simp only [map_add, map_smul, smul_eq_mul]
    exact (near_zero _ _ (hx i)).mono fun _ h ↦ h.2
  have hi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → α i (x + t • z) ≠ α j (x + t • z) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' ↦ False.elim (h' h)
    have hn' := hz ⟨(i,j), h⟩
    let b := α i - α j
    have hu : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), b (x + t • z) ≠ 0 := by
      simp only [map_add, map_smul, smul_eq_mul]
      by_cases he : b x = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [he, zero_add]
        exact mul_ne_zero (show 0 < t from ht).ne' hn'
      exact (near_zero _ _ he).mono fun _ hh ↦ hh.1
    exact hu.mono fun _ hu' _ ↦ sub_ne_zero.mp hu'
  obtain ⟨t, ht, ht'⟩ := (hs.and hi).exists
  exact ⟨_, ht, fun {i j} he ↦ by_contra fun h ↦ ht' i j h he⟩

include hα hp

/-- There is an adjacent chamber with one fewer negative sign.

Blueprint: unitary_shimura.minimal_galleries
-/
theorem previous_chamber (x : A) (hx : ∀ i, α i x ≠ 0) (S : Finset ι)
    (hS : ∀ i, i ∈ S ↔ α i x < 0) (hn : S.Nonempty) :
    ∃ i ∈ S, ∃ y : A, (∀ j, α j y ≠ 0) ∧ ∀ j, j ∈ S.erase i ↔ α j y < 0 := by
  obtain ⟨w, hw, hi⟩ := perturb α hα x hx
  obtain ⟨i, h, hm⟩ := S.exists_max_image (fun i ↦ α i w) hn
  have hs (j : ι) : j ∈ S ↔ α j w < 0 := (hS j).trans (hw j).symm
  have hg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j, α j (w + (-α i w + t) • p) ≠ 0 ∧
      (j ∈ S.erase i ↔ α j (w + (-α i w + t) • p) < 0) := by
    apply eventually_all.mpr
    intro j
    simp only [Finset.mem_erase, map_add, map_smul, smul_eq_mul, hp, mul_one]
    by_cases hj : j ∈ S.erase i
    · obtain ⟨hne, hmj⟩ := Finset.mem_erase.mp hj
      have hl : α j w < α i w := lt_of_le_of_ne (hm j hmj) (fun e ↦ hne (hi e))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hl))] with t ht
      have ht' : t < α i w - α j w := ht
      have hneg : α j w + (-α i w + t) < 0 := by linarith
      exact ⟨hneg.ne, iff_of_true ⟨hne, hmj⟩ hneg⟩
    · have hl : α i w ≤ α j w := by
        by_cases he : j = i
        · rw [he]
        have hu : j ∉ S := fun hu ↦ hj (Finset.mem_erase.mpr ⟨he, hu⟩)
        exact ((hs i).mp h).le.trans (le_of_not_gt (fun h' ↦ hu ((hs j).mpr h')))
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have hpos : 0 < α j w + (-α i w + t) := by linarith
      exact ⟨hpos.ne', iff_of_false (fun H ↦ hj (Finset.mem_erase.mpr H)) hpos.not_gt⟩
  obtain ⟨t, ht⟩ := hg.exists
  exact ⟨i, h, _, fun j ↦ (ht j).1, fun j ↦ (ht j).2⟩

/-- For a full indexing of the chambers every endpoint admits a
minimal string, with exactly one new separating wall at each step.

Blueprint: unitary_shimura.minimal_galleries
-/
theorem minimal_gallery {I : Type*} (S : I → Finset ι) (hS : Function.Injective S)
    (hx : ∀ a, ∃ x, (∀ i, α i x ≠ 0) ∧ (∀ i, i ∈ S a ↔ α i x < 0))
    (hy : ∀ x, (∀ i, α i x ≠ 0) → ∃ a, ∀ i, i ∈ S a ↔ α i x < 0)
    (a : I) (ha : S a = ∅) (b : I) :
    ∃ P : ℕ → I, P 0 = a ∧ P (S b).card = b ∧
      ∀ j < (S b).card, S (P j) ⊆ S (P (j+1)) ∧ (S (P (j+1)) \ S (P j)).card = 1 := by
  generalize he : (S b).card = n
  induction n generalizing b with
  | zero =>
    have hab : a = b := hS (ha.trans (Finset.card_eq_zero.mp he).symm)
    exact ⟨fun _ ↦ a, rfl, hab, fun j hj ↦ False.elim (Nat.not_lt_zero j hj)⟩
  | succ n ih =>
    obtain ⟨x, h₁, h₂⟩ := hx b
    obtain ⟨i, hi, y, hyv, hyS⟩ := previous_chamber α hα p hp x h₁ _ h₂
      (Finset.card_pos.mp (by omega))
    obtain ⟨c, hc⟩ := hy y hyv
    have ec : S c = (S b).erase i := Finset.ext fun j ↦ (hc j).trans (hyS j).symm
    have hn : (S c).card = n := by rw [ec, Finset.card_erase_of_mem hi, he, Nat.add_sub_cancel]
    obtain ⟨P, h₀, hP, hs⟩ := ih c hn
    refine ⟨fun j ↦ if j ≤ n then P j else b, by simpa using h₀, by simp, ?_⟩
    intro j hj
    dsimp only
    by_cases hk : j < n
    · rw [if_pos (by omega), if_pos (by omega)]
      exact hs j hk
    have hje : j = n := by omega
    subst j
    rw [if_pos le_rfl, hP, if_neg (by omega), ec]
    refine ⟨Finset.erase_subset _ _, ?_⟩
    have hw : S b \ (S b).erase i = {i} := by
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      by_cases hti : t = i <;> simp [hti, hi]
    rw [hw, Finset.card_singleton]

end Langlands.RealCoveringGroups.StandardIntegral
