import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.GoodFiltration
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower

/-! # A finite degree detecting vanishing of the coinvariants -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {i : u →ₗ⁅ℂ⁆ g}

/-- A finite-dimensional subspace of an increasing union lies in a
single degree.

Blueprint: harish_chandra.filtration_absorption
-/
theorem bounded_degree {F : ℕ → Submodule ℂ V} (hm : Monotone F)
    (S : Submodule ℂ V) [Module.Finite ℂ S] (h : S ≤ ⨆ n, F n) : ∃ n, S ≤ F n := by
  have hc := (Submodule.fg_iff_compact S).mp (Module.Finite.iff_fg.mp inferInstance)
  obtain ⟨s,hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hc F h
  exact ⟨s.sup id,hs.trans (iSup_le fun _ ↦ iSup_le fun hi ↦ hm (Finset.le_sup (f := id) hi))⟩

/-- If the subalgebra coinvariants vanish, some finite part of the
filtration is contained in the subalgebra action on the preceding part.

Blueprint: harish_chandra.filtration_absorption
-/
theorem HasGoodFiltration.absorption [Module.Finite ℂ g]
    (h : HasGoodFiltration σ i) (hz : Jacquet.power (Set.range (σ.comp i)) 1 = ⊤) (v : V) :
    ∃ L F : Submodule ℂ V, Module.Finite ℂ F ∧ v ∈ F ∧ L ≤ F ∧
      (∀ X, ∀ w ∈ L, σ X w ∈ F) ∧ F ≤ ⨆ Y : u, L.map (σ (i Y)) := by
  obtain ⟨W,hw,hg,N,hN⟩ := h
  let F := filtration σ W
  let U := fun n ↦ ⨆ Y : u, (F n).map (σ (i Y))
  have hm : Monotone F := filtration_mono σ W
  have hu : Monotone U := fun _ _ hn ↦ iSup_mono fun _ ↦ Submodule.map_mono (hm hn)
  have ht : ⨆ n, F n = ⊤ := by
    refine hg _ (le_iSup F 0) (fun X ↦ ?_)
    exact iSup_le fun n w hw ↦ (le_iSup F (n+1)) (act_mem σ W X hw)
  have hv (w : V) : ∃ n, w ∈ F n :=
    (Submodule.mem_iSup_of_directed F hm.directed_le).mp (ht.symm ▸ Submodule.mem_top)
  have hall : Jacquet.power (Set.range (σ.comp i)) 1 ≤ ⨆ n, U n := by
    apply Jacquet.power_le
    rintro _ ⟨Y,rfl⟩ w _
    obtain ⟨n,hn⟩ := hv w
    exact (le_iSup U n) ((le_iSup (fun Y ↦ (F n).map (σ (i Y))) Y) ⟨w,hn,rfl⟩)
  rw [hz] at hall
  have : Module.Finite ℂ (F N) := filtration_finite σ W N
  obtain ⟨b,hb⟩ := bounded_degree hu (F N) (le_top.trans hall)
  have hsub (j : ℕ) (hj : N ≤ j) : F j ≤ U (max b j) := by
    induction j, hj using Nat.le_induction with
    | base => exact hb.trans (hu (le_max_left _ _))
    | succ j hj ih =>
      refine (stabilization σ W i hN (Nat.le_succ_of_le hj)).trans ?_
      rw [lower]
      exact sup_le (ih.trans (hu (max_le_max le_rfl (Nat.le_succ _))))
        (hu ((Nat.le_succ _).trans (le_max_right _ _)))
  obtain ⟨d,hd⟩ := hv v
  let n := max (max b N) d
  have hn : N ≤ n := (le_max_right b N).trans (le_max_left _ _)
  have hn' : b ≤ n := (le_max_left b N).trans (le_max_left _ _)
  refine ⟨F n,F (n+1),filtration_finite σ W _,
    hm ((le_max_right _ d).trans (Nat.le_succ n)) hd,hm (Nat.le_succ n),
    fun X _ hw ↦ act_mem σ W X hw,
    (stabilization σ W i hN (Nat.le_succ_of_le hn)).trans ?_⟩
  rw [lower]
  exact sup_le (by simpa only [max_eq_right hn'] using hsub n hn) le_rfl

end Langlands.HarishChandra.Osborne
