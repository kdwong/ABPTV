import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneDegree

/-! # Finite generation from the vanishing of one degree -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g)

/-- Once a degree is zero, all higher degrees vanish as well.

Blueprint: harish_chandra.osborne_stabilization
-/
theorem stabilization {N : ℕ} (hN : filtration σ W N ≤ lower σ W i N)
    {n : ℕ} (hn : N ≤ n) : filtration σ W n ≤ lower σ W i n := by
  induction n, hn using Nat.le_induction with
  | base => exact hN
  | succ n _ ih =>
    exact filtration_le σ W (previous σ W i n) fun X _ hv ↦ act_lower σ W i X n (ih hv)

/-- A finite generating subspace over the smaller Lie algebra is
obtained by taking all vectors up to the vanishing degree.

Blueprint: harish_chandra.osborne_stabilization
-/
theorem finite_of_degree [Module.Finite ℂ g] [Module.Finite ℂ W]
    (hW : ∀ L : Submodule ℂ V, W ≤ L → (∀ X, L ≤ L.comap (σ X)) → L = ⊤)
    {N : ℕ} (hN : filtration σ W N ≤ lower σ W i N) :
    IsFinitelyGeneratedLieAction (σ.comp i) := by
  have := filtration_finite σ W N
  obtain ⟨S,hS,h⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp this)
  refine (lie_generation_iff _).mpr ⟨S,hS,fun L hL hu ↦ ?_⟩
  have hb : filtration σ W N ≤ L := h ▸ Submodule.span_le.mpr hL
  have hh (n : ℕ) : filtration σ W n ≤ L := by
    rcases le_total n N with hn|hn
    · exact (filtration_mono σ W hn).trans hb
    induction n, hn using Nat.le_induction with
    | base => exact hb
    | succ n hn ih =>
      refine (stabilization σ W i hN (Nat.le_succ_of_le hn)).trans ?_
      rw [lower]
      exact sup_le ih (iSup_le fun Y ↦ Submodule.map_le_iff_le_comap.mpr fun v hv ↦
        hu Y (ih hv))
  have ht : ⨆ n, filtration σ W n = ⊤ := by
    refine hW _ (le_iSup (filtration σ W) 0) (fun X ↦ ?_)
    apply iSup_le
    exact fun n v hv ↦ (le_iSup (filtration σ W) (n+1)) (act_mem σ W X hv)
  exact top_unique (ht ▸ (iSup_le hh : ⨆ n, filtration σ W n ≤ L))

end Langlands.HarishChandra.Osborne
