import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.TriangularPolynomial
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.TriangularRefinement
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneTrace

/-! # A polynomial for a vector killed by positive root spaces -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u n : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [LieRing n] [LieAlgebra ℂ n] [Module.Finite ℂ g]
  {i : u →ₗ⁅ℂ⁆ g} {H Δ : g} {S : Set g} {j : n →ₗ⁅ℂ⁆ g}
  (hr : IsRefinement i H Δ S j)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι g)
  (ho : ∀ k l, k ≠ l → A k l ∈ LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S)
  (hs : LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S ⊔
    Submodule.span ℂ (Set.range fun k ↦ A k k) = ⊤)
  (ha : ∀ k, ⁅Δ,A k k⁆ = 0)

include hr ho hs ha

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The grading operator may differ from the action of the refining element
by an arbitrary commuting operator.

Blueprint: harish_chandra.refined_polynomial
-/
theorem IsRefinement.polynomial (σ : g →ₗ⁅ℂ⁆ End ℂ V)
    (v : V) (hv : ∀ X ∈ S, σ X v = 0)
    (D : End ℂ V) (hd : D v = 0) (he : ∀ X w, D (σ X w) - σ X (D w) = σ ⁅Δ,X⁆ w)
    (ht : ∀ d : ℕ, 0 < d → ∃ c : ℂ, (A.map σ ^ d).trace v = c • v) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ aeval (σ H) p v = 0 := by
  let W := Submodule.span ℂ ({v} : Set V)
  have hw (X) (hX : X ∈ S) : W ≤ W.comap (σ X) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (show σ X v ∈ W by rw [hv X hX]; exact W.zero_mem))
  obtain ⟨N,hN⟩ := degree_of_triangular σ W j A S hw ho hs (by
    intro d hd'
    obtain ⟨c,hc⟩ := ht d hd'
    refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change (A.map σ ^ d).trace v ∈ W
    rw [hc]
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_singleton _)))
  have hz : W ≤ LinearMap.ker D := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd)
  have hu (Y) : j Y ∈ Submodule.span ℂ {X | ∃ c : ℂ, c.re < 0 ∧
      ∀ w, D (σ X w) - σ X (D w) = c • σ X w} := by
    refine Submodule.span_mono ?_ (hr.negative Y)
    rintro X ⟨c,hc,hX⟩
    exact ⟨c,hc,fun w ↦ by rw [he,hX,map_smul,LinearMap.smul_apply]⟩
  refine triangular_polynomial σ W j D (fun _ hx ↦ hz hx) ?_ hu hN H
    (fun w ↦ sub_eq_zero.mp (by rw [he,hr.commute,map_zero,LinearMap.zero_apply]))
    v (Submodule.subset_span (Set.mem_singleton _))
  suffices hl : LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S ⊔
      Submodule.span ℂ (Set.range fun k ↦ A k k) ≤ Submodule.span ℂ {Y | W ≤ W.comap (σ Y) ∨
        ∃ c : ℂ, c.re ≤ 0 ∧ ∀ w, D (σ Y w) - σ Y (D w) = c • σ Y w} by
    rw [hs] at hl
    exact fun X ↦ hl (Submodule.mem_top)
  refine sup_le (sup_le ?_ (Submodule.span_le.mpr ?_)) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨Y,rfl⟩
    refine Submodule.span_mono ?_ (hu Y)
    rintro Z ⟨c,hc,he'⟩
    exact Or.inr ⟨c,hc.le,he'⟩
  · exact fun Z hZ ↦ Submodule.subset_span (Or.inl (hw Z hZ))
  rintro _ ⟨k,rfl⟩
  exact Submodule.subset_span (Or.inr ⟨0,le_rfl,fun w ↦ by
    rw [he,ha,map_zero,LinearMap.zero_apply,zero_smul]⟩)

end Langlands.HarishChandra.Osborne
