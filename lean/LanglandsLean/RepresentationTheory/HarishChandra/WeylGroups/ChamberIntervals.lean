import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.MinimalGalleries
import Mathlib.Logic.Relation

/-! # Oriented strings inside an interval of chambers -/

noncomputable section

open Relation

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι A I : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A] [Module ℝ A]
  (α : ι → Module.Dual ℝ A) (hα : Function.Injective α) (p : A) (hp : ∀ t, α t p = 1)
  (C : I → Finset ι) (hC : Function.Injective C)
  (hx : ∀ i, ∃ x, (∀ t, α t x ≠ 0) ∧ (∀ t, t ∈ C i ↔ α t x < 0))
  (hy : ∀ x, (∀ t, α t x ≠ 0) → ∃ i, ∀ t, t ∈ C i ↔ α t x < 0)

include hα hp hx hy

private theorem previous_in_interval (i j : I) (h : C i ⊆ C j) (hn : C j \ C i ≠ ∅) :
    ∃ k, C i ⊆ C k ∧ ∃ t ∈ C j, C k = (C j).erase t := by
  obtain ⟨x,hx₁,hx₂⟩ := hx i
  obtain ⟨y,hy₁,hy₂⟩ := hx j
  let β := fun t ↦ (α t x)⁻¹ • α t
  have hb (t : ι) (z : A) : β t z = (α t x)⁻¹ * α t z := rfl
  have hβ : Function.Injective β := by
    intro t u he
    have he' := LinearMap.congr_fun he p
    rw [hb,hb,hp,hp,mul_one,mul_one] at he'
    apply hα
    change (α t x)⁻¹ • α t = (α u x)⁻¹ • α u at he
    rw [he'] at he
    exact smul_right_injective _ (inv_ne_zero (hx₁ u)) he
  have hneg {x y : ℝ} (h : 0 < x) : x*y < 0 ↔ y < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ h : x*y < x*0 ↔ y < 0)
  have hS (t : ι) : t ∈ C j \ C i ↔ β t y < 0 := by
    rw [Finset.mem_sdiff,hx₂,hy₂,hb]
    rcases lt_or_gt_of_ne (hx₁ t) with ht | ht
    · have h' := (hy₂ t).mp (h ((hx₂ t).mpr ht))
      exact iff_of_false (fun e ↦ e.2 ht) (mul_pos_of_neg_of_neg (inv_neg''.mpr ht) h').not_gt
    · exact (and_iff_left ht.not_gt).trans (hneg (inv_pos.mpr ht)).symm
  obtain ⟨t,ht,z,hz,hz'⟩ := previous_chamber β hβ x (fun i ↦ inv_mul_cancel₀ (hx₁ i)) y
    (fun i ↦ mul_ne_zero (inv_ne_zero (hx₁ i)) (hy₁ i)) _ hS (Finset.nonempty_iff_ne_empty.mpr hn)
  have hz₀ (r) : α r z ≠ 0 := fun he ↦ hz r (by rw [hb,he,mul_zero])
  obtain ⟨k,hk⟩ := hy z hz₀
  obtain ⟨ht₁,ht₂⟩ := Finset.mem_sdiff.mp ht
  have hk' : C k = (C j).erase t := by
    ext r
    rw [hk]
    by_cases hi : r ∈ C i
    · have hr : r ≠ t := fun hr ↦ ht₂ (hr ▸ hi)
      have hnz : α r z < 0 := by
        by_contra! hnz
        have hs := (hz' r).mpr (show β r z < 0 from
          mul_neg_of_neg_of_pos (inv_neg''.mpr ((hx₂ r).mp hi)) (lt_of_le_of_ne hnz (hz₀ r).symm))
        exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hs).2).2 hi
      exact iff_of_true hnz (Finset.mem_erase.mpr ⟨hr,h hi⟩)
    · have hpos := lt_of_le_of_ne (not_lt.mp (mt (hx₂ r).mpr hi)) (hx₁ r).symm
      have hs := hz' r
      rw [hb,hneg (inv_pos.mpr hpos)] at hs
      simpa only [Finset.mem_erase,Finset.mem_sdiff,hi,not_false_eq_true,and_true] using hs.symm
  exact ⟨k,fun r hr ↦ hk'.symm ▸ Finset.mem_erase.mpr
    ⟨fun he ↦ ht₂ (he ▸ hr),h hr⟩,t,ht₁,hk'⟩

include hC

/-- Inclusion of negative sign sets is exactly reachability by
one-wall steps, with no Weyl group hypothesis.

Blueprint: unitary_shimura.chamber_intervals
-/
theorem chamber_interval (i j : I) :
    ReflTransGen (fun a b ↦ C a ⊆ C b ∧ (C b \ C a).card = 1) i j ↔ C i ⊆ C j := by
  constructor
  · intro h
    induction h with
    | refl => exact Finset.Subset.refl _
    | tail _ h ih => exact ih.trans h.1
  · intro h
    induction j using WellFounded.induction (measure (fun j ↦ (C j).card)).wf with
    | h j ih =>
      by_cases he : C j \ C i = ∅
      · have hij := hC (Finset.Subset.antisymm h (Finset.sdiff_eq_empty_iff_subset.mp he))
        rw [hij]
      obtain ⟨k,hk,t,ht,he⟩ := previous_in_interval α hα p hp C hx hy i j h he
      have hlt : (C k).card < (C j).card := by rw [he]; exact Finset.card_erase_lt_of_mem ht
      apply (ih k hlt hk).tail
      rw [he]
      refine ⟨Finset.erase_subset _ _,?_⟩
      have h' : C j \ (C j).erase t = {t} := by
        ext r
        by_cases hr : r = t <;> simp [hr,ht]
      rw [h',Finset.card_singleton]

end Langlands.RealCoveringGroups.StandardIntegral
