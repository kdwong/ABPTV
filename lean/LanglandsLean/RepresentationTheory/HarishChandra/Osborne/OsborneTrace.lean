import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneSymbols
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneProducts
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneMatrix
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CommutingPowers

/-! # A trace criterion for vanishing of the graded quotient -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V] (σ : g →ₗ⁅ℂ⁆ End ℂ V)
  (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι g)

/-- A vanishing degree requires only stability under the trace operators.

Blueprint: harish_chandra.osborne_trace
-/
theorem degree_of_traces (L : Submodule ℂ g) (hz : L ≤ LinearMap.ker (symbol σ W i))
    (hd : ∀ j k, j ≠ k → A j k ∈ L)
    (hs : L ⊔ Submodule.span ℂ (Set.range fun j ↦ A j j) = ⊤)
    (ht : ∀ d : ℕ, 0 < d → W ≤ W.comap (A.map σ ^ d).trace) :
    ∃ n, filtration σ W n ≤ lower σ W i n := by
  let s := symbol σ W i
  have hd' (j k) (hj : j ≠ k) : s (A j k) = 0 := hz (hd j k hj)
  have hs' (X) : s X ∈ Submodule.span ℂ (Set.range fun j ↦ s (A j j)) := by
    have hx : X ∈ L ⊔ Submodule.span ℂ (Set.range fun j ↦ A j j) := hs.symm ▸ Submodule.mem_top
    obtain ⟨Y,hY,Z,hZ,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, show s Y = 0 from hz hY,zero_add]
    exact (Submodule.span_le.mpr (fun t (ht : t ∈ Set.range fun j ↦ A j j) ↦ by
      obtain ⟨j,rfl⟩ := ht
      exact Submodule.subset_span ⟨j,rfl⟩) :
        Submodule.span ℂ (Set.range fun j ↦ A j j) ≤
        (Submodule.span ℂ (Set.range fun j ↦ s (A j j))).comap s) hZ
  let p := fun v : W ↦ piece σ W i 0 ⟨v.val,v.property⟩
  obtain ⟨n,hn⟩ := commuting_powers s (fun j ↦ A j j) (Set.range p)
    (symbol_commute σ W i) hs' (by
      rintro d hd₀ _ ⟨v,rfl⟩
      exact trace_piece σ W i A hd' d hd₀ (ht d hd₀) v)
  exact ⟨n,degree_of_products σ W i n fun l hl v ↦
    hn l hl (p v) ⟨v,rfl⟩⟩

/-- For a triangular decomposition one can take the lower Lie algebra
together with any family stabilizing the inducing space.

Blueprint: harish_chandra.osborne_trace
-/
theorem degree_of_triangular (S : Set g) (hS : ∀ X ∈ S, W ≤ W.comap (σ X))
    (hd : ∀ j k, j ≠ k → A j k ∈ LinearMap.range i.toLinearMap ⊔ Submodule.span ℂ S)
    (hs : LinearMap.range i.toLinearMap ⊔ Submodule.span ℂ S ⊔
      Submodule.span ℂ (Set.range fun j ↦ A j j) = ⊤)
    (ht : ∀ d : ℕ, 0 < d → W ≤ W.comap (A.map σ ^ d).trace) :
    ∃ n, filtration σ W n ≤ lower σ W i n := by
  refine degree_of_traces σ W i A _ (sup_le ?_ (Submodule.span_le.mpr ?_)) hd hs ht
  · rintro _ ⟨Y,rfl⟩
    exact symbol_nil σ W i Y
  exact fun X hX ↦ symbol_stable σ W i _ (hS X hX)

end Langlands.HarishChandra.Osborne
