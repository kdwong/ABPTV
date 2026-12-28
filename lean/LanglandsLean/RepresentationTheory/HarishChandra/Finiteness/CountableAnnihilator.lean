import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.ShiftFunctional
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Basic

/-! # Countable dimension of a full annihilator implies finite codimension -/

noncomputable section

open Module

namespace Langlands.HarishChandra

/-- An infinite-dimensional quotient would allow all geometric
sequences among the restrictions of the annihilator.

Blueprint: harish_chandra.countable_annihilator
-/
theorem finite_of_countable_annihilator {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ V) {s : Set (Dual ℂ V)} (hs : s.Countable)
    (hu : U.dualAnnihilator ≤ Submodule.span ℂ s) : Module.Finite ℂ (V ⧸ U) := by
  classical
  let e := Module.Free.chooseBasis ℂ (V ⧸ U)
  let J := Module.Free.ChooseBasisIndex ℂ (V ⧸ U)
  by_cases hi : Finite J
  · exact Module.Finite.of_basis e
  have : Infinite J := not_finite_iff_infinite.mp hi
  let j := Infinite.natEmbedding J
  choose v hv using fun n ↦ U.mkQ_surjective (e (j n))
  let p : Dual ℂ V →ₗ[ℂ] (ℕ → ℂ) := LinearMap.pi fun n ↦ Dual.eval ℂ V (v n)
  have ht (a : ℕ → ℂ) : a ∈ Submodule.span ℂ (p '' s) := by
    let f : Dual ℂ (V ⧸ U) := e.constr ℂ (Function.extend j a 0)
    have hf : f.comp U.mkQ ∈ U.dualAnnihilator := by
      refine (U.mem_dualAnnihilator _).mpr fun w hw ↦ ?_
      rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero U).mpr hw,map_zero]
    rw [← Submodule.map_span]
    refine ⟨_,hu hf,funext fun n ↦ ?_⟩
    change f (U.mkQ (v n)) = a n
    rw [hv]
    exact (e.constr_basis ℂ _ (j n)).trans (j.injective.extend_apply a 0 n)
  let d := fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0
  have hc := Formal.countable_parameters (d := d) (by simp [d]) (hs.image p)
  obtain ⟨z,hz⟩ := (hc.dense_compl ℂ).nonempty
  exact (hz (ht (Formal.solution d z))).elim

end Langlands.HarishChandra
