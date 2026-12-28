import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.QuadraticSymbol
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneProducts
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneSymbols
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CommutingPowers

/-! # Finite-dimensionality from polynomial relations in spanning directions -/

noncomputable section

open Module Langlands.HarishChandra.Casimir

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [AddCommGroup V] [Module ℂ V] [Fintype ι]

set_option maxHeartbeats 750000 in
/-- The quadratic products need only annihilate the given generators.

Blueprint: harish_chandra.finite_polynomial_orbit
-/
theorem finite_polynomial_orbit (σ : g →ₗ⁅ℂ⁆ End ℂ V) (W : Submodule ℂ V) [Module.Finite ℂ W]
    (X : ι → g) (hX : Submodule.span ℂ (Set.range X) = ⊤)
    (h : ∀ i, ∃ L : List ℝ, W ≤ LinearMap.ker (quadraticProduct (σ (X i)) L)) :
    ∃ U : Submodule ℂ V, W ≤ U ∧ Module.Finite ℂ U ∧ ∀ Y, U ≤ U.comap (σ Y) := by
  let j : g →ₗ⁅ℂ⁆ g := 0
  let s := symbol σ W j
  let p := fun v : W ↦ piece σ W j 0 ⟨v.val,v.property⟩
  have hx (Y) : s Y ∈ Submodule.span ℂ (Set.range fun i ↦ s (X i)) := by
    have hle : Submodule.span ℂ (Set.range X) ≤
        (Submodule.span ℂ (Set.range fun i ↦ s (X i))).comap s := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i,rfl⟩
    exact hle (hX.symm ▸ Submodule.mem_top)
  have hs (i) : ∃ d : ℕ, ∀ w ∈ Set.range p, (s (X i) ^ d) w = 0 := by
    obtain ⟨L,hL⟩ := h i
    refine ⟨L.length * 2,?_⟩
    rintro _ ⟨v,rfl⟩
    obtain ⟨hv,he⟩ := quadratic_piece σ W j (X i) L v
    exact he.symm.trans ((piece_zero σ W j _ ⟨_,hv⟩).mpr (by
      change quadraticProduct (σ (X i)) L v.val ∈ _
      rw [LinearMap.mem_ker.mp (hL v.property)]
      exact Submodule.zero_mem _))
  obtain ⟨n,hn⟩ := commuting_products s X (Set.range p) (symbol_commute σ W j) hx (Or.inr hs)
  have he := degree_of_products σ W j n (fun l hl v ↦ hn l hl (p v) ⟨v,rfl⟩)
  cases n with
  | zero =>
    rw [filtration,lower] at he
    exact ⟨⊥,he,inferInstance,fun _ ↦ bot_le⟩
  | succ n =>
    have h₀ : lower σ W j (n+1) ≤ filtration σ W n := by
      rw [lower]
      refine sup_le le_rfl (iSup_le fun Y ↦ ?_)
      rintro _ ⟨v,_,rfl⟩
      change σ 0 v ∈ _
      rw [map_zero,LinearMap.zero_apply]
      exact Submodule.zero_mem _
    exact ⟨filtration σ W n,filtration_mono σ W (Nat.zero_le n),filtration_finite σ W n,
      fun Y _ hv ↦ h₀ (he (act_mem σ W Y hv))⟩

end Langlands.HarishChandra.Osborne
