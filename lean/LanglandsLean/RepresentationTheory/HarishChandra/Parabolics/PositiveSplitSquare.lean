import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetDivergence
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting
import Mathlib.Algebra.Lie.TraceForm

/-! # The sum of squares for a real split adjoint action -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

set_option maxHeartbeats 950000 in
/-- The Killing square of a noncentral real split element is positive.

Blueprint: harish_chandra.positive_split_square
-/
theorem positive_split_square {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [Module.Finite ℂ g] (a : g)
    (hs : ⊤ ≤ Submodule.span ℂ {Y : g | ∃ r : ℝ, ⁅a,Y⁆ = (r : ℂ) • Y})
    (h : ∃ X : g, ⁅a,X⁆ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ killingForm ℂ g a a = (r : ℂ) := by
  classical
  let T := {Y : g | ∃ r : ℝ, ⁅a,Y⁆ = (r : ℂ) • Y}
  obtain ⟨S,hS,hs',hi⟩ := exists_linearIndependent ℂ T
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : S → g)) := by
    rw [Subtype.range_coe,hs']
    exact hs
  let d : Basis S ℂ g := Basis.mk hi hsp
  let _ := FiniteDimensional.fintypeBasisIndex d
  have hd (i : S) : ∃ r : ℝ, ⁅a,d i⁆ = (r : ℂ) • d i := by
    unfold d
    rw [Basis.mk_apply]
    exact hS i.property
  choose r hr using hd
  have hn : ∃ i, r i ≠ 0 := by
    by_contra! hn
    have he : ad ℂ g a = 0 := d.ext fun i ↦ by
      rw [ad_apply,hr,hn,Complex.ofReal_zero,zero_smul,LinearMap.zero_apply]
    obtain ⟨X,hX⟩ := h
    exact hX (show ad ℂ g a X = 0 by rw [he,LinearMap.zero_apply])
  obtain ⟨i,hi⟩ := hn
  refine ⟨∑ i, r i ^ 2,
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩,?_⟩
  change LinearMap.trace ℂ g ((ad ℂ g a).comp (ad ℂ g a)) = _
  rw [← Jet.contract_trace d,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.comp_apply,ad_apply,ad_apply,hr,lie_smul,hr,map_smul,map_smul,
    Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,smul_eq_mul,
    mul_one,Complex.ofReal_pow,pow_two]

end Langlands.HarishChandra.Parabolic
