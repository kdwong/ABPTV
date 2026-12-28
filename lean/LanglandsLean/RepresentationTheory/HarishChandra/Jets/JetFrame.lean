import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetAction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Dual families in a nondegenerate bilinear form -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jet

/-- An arbitrary basis may be paired with its left dual basis.

Blueprint: harish_chandra.jet_frame
-/
theorem exists_dual_pair {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] {B : L →ₗ[ℂ] Dual ℂ L} (hb : Function.Injective B)
    (d : Basis ι ℂ L) : ∃ z : ι → L, IsDualPair B d z := by
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hb
  choose z hz using fun i ↦ hs (d.coord i)
  refine ⟨z,fun X ↦ ?_,fun X ↦ ?_⟩
  · simp only [hz,Basis.coord_apply,d.sum_repr]
  apply hb
  refine LinearMap.ext fun Y ↦ ?_
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hz,
    Basis.coord_apply,smul_eq_mul,mul_comm (B X (d _))]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (B X) (d.sum_repr Y)

end Langlands.HarishChandra.Jet
