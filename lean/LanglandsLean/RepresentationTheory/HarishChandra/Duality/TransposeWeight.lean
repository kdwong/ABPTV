import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.AverageTranspose

/-! # The opposite grading on the contragredient -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  {C T : End ℂ Y} {A B : End ℂ V} {χ : ℂ} {j : Y →ₗ[ℂ] Dual ℂ V}

/-- The transpose commutator has positive weight.

Blueprint: harish_chandra.transpose_weight
-/
theorem transpose_weight (hi : Function.Injective j)
    (hc : ∀ y, j (C y - χ • y) = (j y).comp A)
    (ht : ∀ y, j (T y) = -(j y).comp B)
    {α : ℝ} (hb : ∀ v, B (A v) = A (B v) + (α : ℂ) • B v) (y : Y) :
    C (T y) - T (C y) = (α : ℂ) • T y := by
  have he (x : Y) (v : V) : j (C x) v = j x (A v) + χ * j x v := by
    have hz := hc x
    rw [map_sub,map_smul,sub_eq_iff_eq_add] at hz
    rw [hz]
    rfl
  apply hi
  rw [map_sub,map_smul]
  apply LinearMap.ext
  intro v
  rw [LinearMap.sub_apply,he,ht,ht,LinearMap.neg_apply,LinearMap.comp_apply,
    LinearMap.neg_apply,LinearMap.comp_apply,LinearMap.neg_apply,LinearMap.comp_apply,
    he,LinearMap.smul_apply,LinearMap.neg_apply,LinearMap.comp_apply,hb,map_add,map_smul,
    smul_eq_mul,smul_eq_mul]
  ring

/-- Stability under precomposition and a scalar shift.

Blueprint: harish_chandra.transpose_weight
-/
theorem transpose_stability {R : Type*} [CommRing R] [Algebra ℂ R]
    {F : V →ₗ[ℂ] R} {m : Dual ℂ R}
    {J : Type*} [Fintype J] {D : J → Derivation ℂ R R}
    (hm : ∀ a f, m (D a f) = 0)
    {b : R} {c : J → R}
    (ha : ∀ v, F (A v) = regularOperator b (regularField D c) (F v))
    (a₀ χ : ℂ) (hc : ∀ y, j (C y) = a₀ • (j y).comp A + χ • j y) :
    let U := (LinearMap.range (coefficientAverage m F)).comap j
    U ≤ U.comap C := by
  intro U y hy
  obtain ⟨g,hg⟩ := hy
  change j (C y) ∈ LinearMap.range (coefficientAverage m F)
  rw [hc,← hg,average_transpose hm ha]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))
    (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))

end Langlands.HarishChandra.Jacquet
