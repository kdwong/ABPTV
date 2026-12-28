import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InnerDominantCartan
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InnerFixedCartan
import Mathlib.Tactic.Linarith

/-! # The full inner stabilizer of a real dominant element fixes its face -/

noncomputable section

open LieAlgebra LieModule Module RootPairing
open scoped Classical

namespace Langlands.HarishChandra.Jacquet

open RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {s : Type u} [LieRing s] [LieAlgebra ℂ s] [Module.Finite ℂ s] [IsKilling ℂ s]
  (t : LieSubalgebra ℂ s) [t.IsCartanSubalgebra] (B : (IsKilling.rootSystem t).Base)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2200000 in
/-- A translation into the dominant chamber proves the pointwise stabilizer assertion.

Blueprint: harish_chandra.inner_fixed_face
-/
theorem inner_fix_face {H Y : t} (a : s ≃ₗ[ℂ] s) (ha : a ∈ innerGroup s)
    (hl : ∀ X W, a ⁅X,W⁆ = ⁅a X,a W⁆) (he : a H = H)
    (hp : ∀ i ∈ B.support, 0 ≤ (i.val H).re)
    (hr : ∀ i : t.root, ∃ r : ℝ, i.val H = (r : ℂ))
    (hr' : ∀ i : t.root, ∃ r : ℝ, i.val Y = (r : ℂ))
    (hv : ∀ i : t.root, i.val H = 0 → i.val Y = 0) : a Y = Y := by
  obtain ⟨Z,hZ,hz,hv'⟩ := transport_fixed_cartan t a hl he hr' hv
  let P := IsKilling.rootSystem t
  let r (i : t.root) (W : t) : ℝ := -(P.root i W).re / (P.root i H).re
  obtain ⟨c,hc⟩ := (Set.finite_range fun j : B.support ↦ max (r j.val Y) (r j.val Z)).bddAbove
  have hdom (W : t) (hw : ∀ i : t.root, i.val H = 0 → i.val W = 0)
      (h : ∀ j ∈ B.support, r j W ≤ c) (i) (hi : i ∈ B.support) :
      0 ≤ (i.val ((c : ℂ) • H + W)).re := by
    change 0 ≤ (P.root i _).re
    rw [map_add,map_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    rcases (hp i hi).eq_or_lt with heq | hpos
    · obtain ⟨v,hv⟩ := hr i
      rw [hv,Complex.ofReal_re] at heq
      have h₀ : i.val H = 0 := by rw [hv,← heq,Complex.ofReal_zero]
      change 0 ≤ c * (i.val H).re + (i.val W).re
      rw [h₀,hw i h₀,Complex.zero_re,mul_zero,add_zero]
    · have hp' : 0 < (P.root i H).re := hpos
      have hd := (div_le_iff₀ hp').mp (show -(P.root i W).re / (P.root i H).re ≤ c from h i hi)
      linarith only [hd]
  have hreal (W : t) (hw : ∀ i : t.root, ∃ v : ℝ, i.val W = (v : ℂ)) (i : t.root) :
      ∃ v : ℝ, i.val ((c : ℂ) • H + W) = (v : ℂ) := by
    obtain ⟨v,hv⟩ := hr i
    obtain ⟨w,hw⟩ := hw i
    refine ⟨c*v+w,?_⟩
    change P.root i _ = _
    rw [map_add,map_smul,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
    exact congrArg₂ (· + ·) (congrArg ((c : ℂ) * ·) hv) hw
  have hd (i) (hi : i ∈ B.support) : max (r i Y) (r i Z) ≤ c :=
    hc (Set.mem_range_self (⟨i,hi⟩ : B.support))
  have h := inner_dominant_cartan t B a ha
    (H := (c : ℂ) • H + Y) (H' := (c : ℂ) • H + Z)
    (by change a ((c : ℂ) • (H : s) + Y) = (c : ℂ) • (H : s) + Z
        rw [map_add,map_smul,he,hZ])
    (hdom Y hv fun i hi ↦ (max_le_iff.mp (hd i hi)).1)
    (hdom Z hv' fun i hi ↦ (max_le_iff.mp (hd i hi)).2)
    (hreal Y hr') (hreal Z hz)
  rw [hZ,add_left_cancel h]

end Langlands.HarishChandra.Jacquet
