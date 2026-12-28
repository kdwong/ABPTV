import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairEmbedding
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Rational fixed vectors and density -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

variable {C H E : Type*} [Group H] [AddCommGroup E] [Module ℂ E]
  {G : ComplexAffineGroup H} {τ : Representation ℂ H E}

/-- A rational fixed vector can be tested on a Zariski dense subset.

Blueprint: harish_chandra.adjoint_density
-/
theorem fixed_of_dense (h : G.IsRational τ) {r : C → H}
    (hd : ∀ f : G.Coord, (∀ k, G.point (r k) f = 0) → f = 0)
    (v : E) (hv : ∀ k, τ (r k) v = v) (a : H) : τ a v = v := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro q
  obtain ⟨f,hf⟩ := h.2 v q
  change ∀ k, G.point k f = q (τ k v) at hf
  have he : f = algebraMap ℂ G.Coord (q v) := sub_eq_zero.mp (hd _ fun k ↦ by
    rw [map_sub,hf,hv,AlgHom.commutes]
    exact sub_self _)
  rw [map_sub,← hf,he,AlgHom.commutes]
  exact sub_self _

end Langlands.HarishChandra
