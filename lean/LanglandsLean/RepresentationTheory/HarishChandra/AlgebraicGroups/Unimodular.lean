import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Vanishing of the adjoint trace -/

noncomputable section

open LieAlgebra

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [HasCentralRadical ℂ g]

/-- A finite dimensional complex reductive Lie algebra is unimodular.

Blueprint: harish_chandra.unimodular
-/
theorem trace_ad_zero (X : g) : LinearMap.trace ℂ g (ad ℂ g X) = 0 := by
  let B := killingForm ℂ g
  let c := (LinearMap.trace ℂ g).comp (ad ℂ g).toLinearMap
  have hc (Z : g) (hZ : ∀ Y, B Y Z = 0) : Z ∈ center ℂ g := by
    rw [← radical_eq_center]
    exact killingCompl_top_le_radical ℂ g
      ((LieIdeal.mem_killingCompl ℂ g ⊤).mpr fun Y _ ↦ hZ Y)
  have hr : c ∈ LinearMap.range B.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro Z hZ
    have hz : Z ∈ center ℂ g := hc Z fun Y ↦ (LieModule.traceForm_comm ℂ g g Y Z).trans
      (LinearMap.congr_fun (show B Z = 0 from hZ) Y)
    have ha : ad ℂ g Z = 0 := by
      rw [← LieHom.mem_ker, ad_ker_eq_self_module_ker, self_module_ker_eq_center]
      exact hz
    change LinearMap.trace ℂ g (ad ℂ g Z) = 0
    rw [ha, map_zero]
  obtain ⟨f, hf⟩ := hr
  obtain ⟨A, rfl⟩ := (Module.evalEquiv ℂ g).surjective f
  have he (Y : g) : B Y A = LinearMap.trace ℂ g (ad ℂ g Y) := LinearMap.congr_fun hf Y
  have hA (Z : g) : ⁅Z,A⁆ ∈ center ℂ g := by
    apply hc
    intro Y
    rw [show B Y ⁅Z,A⁆ = B ⁅Y,Z⁆ A from (LieModule.traceForm_apply_lie_apply ℂ g g Y Z A).symm,
      he, LieHom.map_lie, LinearMap.trace_lie]
  have hzero : (ad ℂ g X).comp (ad ℂ g A) = 0 := by
    refine LinearMap.ext fun Y ↦ ?_
    change ⁅X,⁅A,Y⁆⁆ = 0
    rw [← lie_skew A Y, lie_neg, neg_eq_zero]
    exact (hA Y) X
  rw [← he]
  change LinearMap.trace ℂ g ((ad ℂ g X).comp (ad ℂ g A)) = 0
  rw [hzero, map_zero]

end Langlands.HarishChandra
