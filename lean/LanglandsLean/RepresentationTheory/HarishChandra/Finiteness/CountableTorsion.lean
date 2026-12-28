import LanglandsLean.RepresentationTheory.HarishChandra.Jets.FiniteTorsion
import Mathlib.Data.Set.Countable
import Mathlib.RingTheory.Finiteness.Basic

/-! # Countable spanning sets for torsion duals and their images -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {E D : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]

/-- Choose a finite spanning set at each order.

Blueprint: harish_chandra.countable_torsion
-/
theorem countable_torsion (N : Set (End ℂ E)) [Module.Finite ℂ (Submodule.span ℂ N)]
    [Module.Finite ℂ (E ⧸ power N 1)] :
    ∃ S : Set (Dual ℂ E), S.Countable ∧ torsion N ≤ Submodule.span ℂ S := by
  choose s hs he using fun j ↦ Submodule.fg_def.mp
    (Module.Finite.iff_fg.mp (finite_torsion N j))
  refine ⟨⋃ j, s j,Set.countable_iUnion (fun j ↦ (hs j).countable),fun f hf ↦ ?_⟩
  obtain ⟨j,hj⟩ := mem_torsion.mp hf
  have hm : f ∈ Submodule.span ℂ (s j) := by
    rw [he]
    exact (Submodule.mem_dualAnnihilator _).mpr hj
  exact Submodule.span_mono (Set.subset_iUnion s j) hm

/-- Countable dimension ascends a filtration spanned by countably
many images at each step.

Blueprint: harish_chandra.countable_torsion
-/
theorem countable_filtration (U : Submodule ℂ E)
    (hs : ∃ S : Set E, S.Countable ∧ U ≤ Submodule.span ℂ S)
    (F : ℕ → Submodule ℂ D) (n : ℕ) (hz : F 0 = ⊥)
    (hstep : ∀ j < n, ∃ T : Set (E →ₗ[ℂ] D), T.Countable ∧
      F (j+1) ≤ F j ⊔ ⨆ t : T, U.map t.val) :
    ∃ S : Set D, S.Countable ∧ F n ≤ Submodule.span ℂ S := by
  obtain ⟨S,hS,hu⟩ := hs
  induction n with
  | zero => exact ⟨∅,Set.countable_empty,hz.le.trans bot_le⟩
  | succ n ih =>
    obtain ⟨R,hR,hr⟩ := ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    obtain ⟨T,hT,ht⟩ := hstep n (Nat.lt_succ_self n)
    have := hT.to_subtype
    let W := fun t : T ↦ t.val '' S
    refine ⟨R ∪ ⋃ t : T, W t,hR.union (Set.countable_iUnion fun _ ↦ hS.image _),
      ht.trans (sup_le (hr.trans (Submodule.span_mono Set.subset_union_left)) (iSup_le fun t ↦ ?_))⟩
    refine (Submodule.map_mono hu).trans ?_
    rw [Submodule.map_span]
    exact Submodule.span_mono ((Set.subset_iUnion W t).trans Set.subset_union_right)

end Langlands.HarishChandra.Jacquet
