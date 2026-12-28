import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CorootProjection
import TauCeti.LinearAlgebra.RootSystem.Positive

/-! # Dominance under restriction and extension by zero -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} {b : R.Base}
  {η T : Type*} [AddCommGroup T] [Module ℂ T]
  {Φ : RootPairing η ℂ (Dual ℂ T) T} {B : Φ.Base}

namespace IsCorootProjection

variable {U : Set T} {Z : Dual ℝ X × Dual ℝ X → T} (h : IsCorootProjection b B Z U)
  (f : Dual ℂ T) (hf : ∀ X ∈ U, f X = 0)

include h hf

private theorem simple (k : η) (hk : k ∈ B.support) :
    ∃ c : b.support → ℝ, (∀ i, 0 ≤ c i) ∧
      f (Φ.coroot k) = ∑ i, (c i : ℂ) * f (Z (R.coroot' i,0)) := by
  obtain ⟨c,hc,he⟩ := h.project k hk
  refine ⟨c,hc,?_⟩
  simpa only [map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero] using hf _ he

variable [Finite η] [Φ.IsCrystallographic] [Φ.IsReduced] [Φ.flip.IsReduced]

/-- A real dominant restricted weight extended by zero is dominant for the full system.

Blueprint: unitary_shimura.coroot_dominance
-/
theorem dominant (hp : ∀ i : b.support, ∃ a : ℝ, 0 ≤ a ∧ f (Z (R.coroot' i,0)) = (a : ℂ))
    (k : η) (hk : B.IsPos k) :
    ∃ a : ℝ, 0 ≤ a ∧ f (Φ.coroot k) = (a : ℂ) := by
  choose a ha ha' using hp
  have hs (i) (hi : i ∈ B.support) : ∃ t : ℝ, 0 ≤ t ∧ f (Φ.coroot i) = (t : ℂ) := by
    obtain ⟨c,hc,he⟩ := h.simple f hf i hi
    refine ⟨∑ j, c j * a j,Finset.sum_nonneg (fun j _ ↦ mul_nonneg (hc j) (ha j)),?_⟩
    simp only [he,ha',Complex.ofReal_sum,Complex.ofReal_mul]
  have hk' := (Base.isPos_flip_iff Φ B k).mpr hk
  refine hk'.induction_on_add hs ?_
  intro i j l hl h₁ hj
  obtain ⟨x,hx,he⟩ := h₁
  obtain ⟨y,hy,he'⟩ := hs j hj
  change Φ.coroot l = Φ.coroot i + Φ.coroot j at hl
  exact ⟨x+y,add_nonneg hx hy,by rw [hl,map_add,he,he',Complex.ofReal_add]⟩

/-- The analogous implication for the real parts of complex weights.

Blueprint: unitary_shimura.coroot_dominance
-/
theorem dominant_re (hp : ∀ i : b.support, 0 ≤ (f (Z (R.coroot' i,0))).re)
    (k : η) (hk : B.IsPos k) : 0 ≤ (f (Φ.coroot k)).re := by
  have hs (i) (hi : i ∈ B.support) : 0 ≤ (f (Φ.coroot i)).re := by
    obtain ⟨c,hc,he⟩ := h.simple f hf i hi
    simp only [he,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (hp j)
  have hk' := (Base.isPos_flip_iff Φ B k).mpr hk
  refine hk'.induction_on_add hs ?_
  intro i j l hl h₁ hj
  change Φ.coroot l = Φ.coroot i + Φ.coroot j at hl
  rw [hl,map_add,Complex.add_re]
  exact add_nonneg h₁ (hs j hj)

end IsCorootProjection

end Langlands.RealCoveringGroups.StandardIntegral
