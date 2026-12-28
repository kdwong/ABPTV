import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularValues

/-! # Regular specialization of solutions of linear equations -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω ι E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
  (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (x : Ω)

/-- Regularity of the right hand sides of a separating linear system
implies regularity of each coordinate of its solution.

Blueprint: harish_chandra.regular_system
-/
theorem regular_system (l : ι → Ω → Dual ℂ E) (hl : ∀ i v, (fun z ↦ l i z v) ∈ R)
    (h₀ : ∀ v, (∀ i, l i x v = 0) → v = 0)
    (b : ι → Ω → ℂ) (hb : ∀ i, ∃ a, HasRegularValue R S x (b i) a)
    (u : Ω → E) (hu : ∀ z ∈ S, ∀ i, l i z (u z) = b i z)
    (f : Dual ℂ E) : ∃ a, HasRegularValue R S x (fun z ↦ f (u z)) a := by
  choose a ha using hb
  unfold HasRegularValue at ha
  choose p hp q hq hpx hpf _ using ha
  let L := fun i z ↦ p i z • l i z
  have hL (i v) : (fun z ↦ L i z v) ∈ R := R.mul_mem (hp i) (hl i v)
  have hL₀ (v) (h : ∀ i, L i x v = 0) : v = 0 := by
    apply h₀
    intro i
    exact (mul_eq_zero.mp (show p i x * l i x v = 0 from h i)).resolve_left (hpx i)
  have hq' (z) (hz : z ∈ S) (i) : L i z (u z) = q i z * 1 := by
    change p i z * l i z (u z) = _
    rw [hu z hz, hpf i z hz, mul_one]
  obtain ⟨d, hd, c, hc, hdx, he⟩ := rational_linear_system R S x L hL hL₀ q hq
    (fun _ ↦ 1) u hq' (fun _ ↦ f) (fun v ↦ R.algebraMap_mem (f v))
  refine ⟨c x / d x, d, hd, c, hc, hdx, fun z hz ↦ ?_, mul_div_cancel₀ _ hdx⟩
  exact (he z hz).trans (mul_one _)

end Langlands.HarishChandra
