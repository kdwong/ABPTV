import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JointShifts

/-! # A single grading and the lower ray of an ordinary exponent -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Y S u : Type*} [AddCommGroup Y] [Module ℂ Y]
    [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
    {τ : u →ₗ⁅ℂ⁆ End ℂ Y} {C : End ℂ Y} {T : S → End ℂ Y} {χ : ℂ}

/-- The passage from a submodule to the ambient module can only subtract
a nonnegative sum of roots from an ordinary exponent.

Blueprint: harish_chandra.relative_lower_ray
-/
theorem relative_lower_ray (hT : Submodule.span ℂ (Set.range τ) = Submodule.span ℂ (Set.range T))
    (hg : IsFinitelyGeneratedLieAction τ)
    (hβ : ∀ s, ∃ b : ℝ, 0 ≤ b ∧ ∀ y, C (T s y) - T s (C y) = (b : ℂ) • T s y)
    (U : Submodule ℂ Y) (hu : ∀ s, U ≤ U.comap (T s)) (hs : U ≤ U.comap C)
    (f : Dual ℂ Y) (hn : ∃ y ∈ U, f y ≠ 0)
    (hf : ∀ s, ∀ y ∈ U, f (T s y) = 0) (he : ∀ y ∈ U, f (C y) = χ • f y) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ g : Dual ℂ Y, g ≠ 0 ∧
      (∀ w ∈ power (Set.range τ) 1, g w = 0) ∧ ∀ w, g (C w) = (χ - r) • g w := by
  classical
  have h₀ (X : u) (v : Y) (hv : v ∈ U) : τ X v ∈ U ∧ f (τ X v) = 0 := by
    have hm : τ X ∈ Submodule.span ℂ (Set.range T) := by
      rw [← hT]
      exact Submodule.subset_span (Set.mem_range_self _)
    generalize τ X = Z at hm ⊢
    induction hm using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨s,rfl⟩ := hX
      exact ⟨hu s hv,hf s v hv⟩
    | zero => simp
    | add _ _ _ _ hx hy =>
      rw [LinearMap.add_apply,map_add,hx.2,hy.2,add_zero]
      exact ⟨U.add_mem hx.1 hy.1,rfl⟩
    | smul z _ _ hx =>
      rw [LinearMap.smul_apply,map_smul,hx.2,smul_zero]
      exact ⟨U.smul_mem z hx.1,rfl⟩
  choose β hβ₀ hβ₁ using hβ
  let b : S → Unit → ℂ := fun s _ ↦ β s
  obtain ⟨l,g,hg',hu',he'⟩ := ordinary_of_relative_joint (fun _ : Unit ↦ C) T b
    (fun s _ ↦ hβ₁ s) hT hg (fun _ _ _ ↦ rfl) U (fun X v hv ↦ (h₀ X v hv).1)
    (fun _ ↦ hs) (fun _ ↦ χ) f hn (fun X v hv ↦ (h₀ X v hv).2) (fun _ ↦ he)
  have hsum (l : List S) : (l.map b).sum () = (((l.map β).sum : ℝ) : ℂ) := by
    induction l with
    | nil => simp
    | cons s l ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih,Complex.ofReal_add]; rfl
  refine ⟨(l.map β).sum,List.sum_nonneg fun x hx ↦ ?_,g,hg',?_,?_⟩
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    exact hβ₀ s
  · have hle : power (Set.range τ) 1 ≤ LinearMap.ker g := by
      refine power_le ?_
      rintro _ ⟨X,rfl⟩ v _
      exact hu' X v
    exact fun _ hv ↦ hle hv
  · intro w
    simpa only [hsum] using he' () w

end Langlands.HarishChandra.Jacquet
