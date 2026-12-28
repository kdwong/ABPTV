import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryWeight

/-! # Linearity of recurring ordinary weights -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V g u I : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  {i : u →ₗ⁅ℂ⁆ g} {Z : I → g} {μ c b : I → ℂ}

/-- Ordinary weights on arbitrary families are restrictions of linear forms.

Blueprint: harish_chandra.linear_weights
-/
theorem IsOrdinaryWeight.extend {σ : g →ₗ⁅ℂ⁆ End ℂ V}
    (h : IsOrdinaryWeight σ i Z μ) :
    ∃ a : Dual ℂ g, ∀ y, a (Z y) = μ y := by
  obtain ⟨f,hf,_,he⟩ := h
  have hx : ∃ v, f v ≠ 0 := by
    by_contra! hn
    exact hf (LinearMap.ext hn)
  obtain ⟨v,hv⟩ := hx
  refine ⟨(f v)⁻¹ • f.comp ((LinearMap.applyₗ v).comp σ.toLinearMap),fun y ↦ ?_⟩
  change (f v)⁻¹ * f (σ (Z y) v) = μ y
  rw [he,smul_eq_mul,mul_left_comm,inv_mul_cancel₀ hv,mul_one]

/-- Two distinct values suffice to recover both linear coefficients.

Blueprint: harish_chandra.linear_weights
-/
theorem linear_weights {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}
    (h : ¬{z : ℂ | IsOrdinaryWeight (σ z) i Z (fun y ↦ c y + z * b y)}.Countable) :
    ∃ a l : Dual ℂ g, (∀ y, a (Z y) = c y) ∧ ∀ y, l (Z y) = b y := by
  let D := {z : ℂ | IsOrdinaryWeight (σ z) i Z (fun y ↦ c y + z * b y)}
  have hi : D.Infinite := fun hf ↦ h hf.countable
  obtain ⟨x,hx⟩ := hi.nonempty
  have hy : ∃ y ∈ D, y ≠ x := by
    by_contra! hn
    exact h ((Set.countable_singleton x).mono (fun y h ↦ hn y h))
  obtain ⟨y,hy,hne⟩ := hy
  obtain ⟨a,ha⟩ := IsOrdinaryWeight.extend hx
  obtain ⟨l,hl⟩ := IsOrdinaryWeight.extend hy
  let t := (y - x)⁻¹ • (l - a)
  have ht (u) : t (Z u) = b u := by
    change (y - x)⁻¹ * (l (Z u) - a (Z u)) = b u
    rw [hl,ha,show c u + y * b u - (c u + x * b u) = (y - x) * b u by ring,
      ← mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_mul]
  refine ⟨a - x • t,t,fun u ↦ ?_,ht⟩
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,ha,ht,add_sub_cancel_right]

end Langlands.HarishChandra.Jacquet
