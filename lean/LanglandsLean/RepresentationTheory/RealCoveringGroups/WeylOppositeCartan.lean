import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # The positive root spaces and half-sum under chamber reversal -/

noncomputable section

open LieAlgebra LieModule
open scoped Classical

namespace Langlands.RealCoveringGroups

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

local notation "P" => IsKilling.rootSystem h
local notation "C(" w ")" => RootPairing.Equiv.coweightEquiv P P w.1

private theorem weyl_root_eval (w : (P).weylGroup) (α : h.root) (X : h) :
    ((P).root (w.1.indexEquiv α)) X = ((P).root α) (C(w) X) := by
  rw [← RootPairing.Hom.root_weightMap_apply P P α w.1.toHom]
  exact DFunLike.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply
    P P X w.1.toHom) ((P).root α)

private theorem root_eval_neg :
    letI := (P).indexNeg
    ∀ (α : h.root) (X : h), ((P).root (-α)) X = -((P).root α) X := by
  intro α X
  change ((P).root ((P).reflectionPerm α α)) X = _
  rw [(P).root_reflectionPerm, (P).reflection_apply_self, LinearMap.neg_apply]

private theorem root_positive_at_opposite_weyl_iff
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) (w : (P).weylGroup)
    (hw : ∀ α : h.root, (α.1 H).re < 0 → 0 < (α.1 (C(w) H)).re)
    (α : h.root) : 0 < (α.1 (C(w) H)).re ↔ (α.1 H).re < 0 := by
  refine ⟨fun hp ↦ ?_, hw α⟩
  by_contra! hn
  have hpos : 0 < (α.1 H).re := lt_of_le_of_ne hn (hreg α).symm
  let := (P).indexNeg
  have ha : (((P).root (-α)) H).re < 0 := by
    rw [root_eval_neg h, Complex.neg_re]
    exact neg_lt_zero.mpr hpos
  have he := hw (-α) ha
  change 0 < (((P).root (-α)) (C(w) H)).re at he
  rw [root_eval_neg h, Complex.neg_re] at he
  exact (not_lt_of_ge (le_of_lt hp)) (neg_pos.mp he)

set_option backward.isDefEq.respectTransparency false in
/-- A Lie automorphism inducing a chamber-reversing Weyl element on
the Cartan sends each positive root space into the opposite root sum.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem positiveRootSubalgebra_mapsTo_opposite_of_weyl
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) (w : (P).weylGroup)
    (hw : ∀ α : h.root, (α.1 H).re < 0 → 0 < (α.1 (C(w) H)).re)
    (f : g ≃ₗ⁅ℂ⁆ g) (hf : ∀ X : h, f (X : g) = (C(w) X : g))
    (X : positiveRootSubalgebra h H) : f (X : g) ∈ positiveRootSubalgebra h (-H) := by
  have hle : (positiveRootSubalgebra h H).toSubmodule ≤
      (positiveRootSubalgebra h (-H)).toSubmodule.comap f.toLinearEquiv.toLinearMap := by
    conv_lhs => simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun ξ ↦ iSup_le fun hξ ↦ ?_
    intro x hx
    change f x ∈ positiveRootSubalgebra h (-H)
    by_cases hx₀ : x = 0
    · rw [hx₀, map_zero]
      exact (positiveRootSubalgebra h (-H)).zero_mem
    let α : h.root := ⟨⟨ξ, fun hbot ↦ hx₀ (by
      have hx' : x ∈ genWeightSpace g (ξ : h → ℂ) := hx
      rw [hbot] at hx'
      exact hx')⟩, by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, fun hzero ↦ ?_⟩
        have hz : ξ H = 0 := congrFun hzero H
        rw [hz, Complex.zero_re] at hξ
        exact (lt_irrefl 0) hξ⟩
    let β := w.1.indexEquiv.symm α
    have hβ (Y : h) : ((P).root β) (C(w) Y) = ξ Y := by
      rw [← weyl_root_eval h w β Y, show w.1.indexEquiv β = α from
        w.1.indexEquiv.apply_symm_apply α]
      rfl
    have hβneg : (β.1 H).re < 0 :=
      (root_positive_at_opposite_weyl_iff h H hreg w hw β).mp (by
        change 0 < (((P).root β) (C(w) H)).re
        rw [hβ]
        exact hξ)
    have hβpos : 0 < (((P).root β) (-H)).re := by
      rw [map_neg, Complex.neg_re]
      exact neg_pos.mpr hβneg
    have hy : f x ∈ rootSpace h ((P).root β) := by
      apply weightSpace_le_genWeightSpace
      apply (mem_weightSpace _ _).mpr
      intro Y
      let Y₀ := (C(w)).symm Y
      have hY : C(w) Y₀ = Y := (C(w)).apply_symm_apply Y
      have hfY : f (Y₀ : g) = (Y : g) := (hf Y₀).trans (congrArg Subtype.val hY)
      have hxY := IsKilling.lie_eq_smul_of_mem_rootSpace hx Y₀
      change ⁅(Y₀ : g), x⁆ = ξ Y₀ • x at hxY
      change ⁅(Y : g), f x⁆ = ((P).root β) Y • f x
      rw [← hfY, ← f.map_lie, hxY, map_smul]
      rw [← hβ Y₀, hY]
    change f x ∈ (⨆ η : Module.Dual ℂ h, ⨆ (_ : 0 < (η (-H)).re),
      rootSpace h (η : h → ℂ))
    exact LieSubmodule.mem_iSup_of_mem ((P).root β) (LieSubmodule.mem_iSup_of_mem hβpos hy)
  exact hle X.property

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition by a Weyl element carrying the chamber to its
opposite negates the half-sum of its positive roots.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem halfSum_comp_coweightEquiv_opposite
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) (w : (P).weylGroup)
    (hw : ∀ α : h.root, (α.1 H).re < 0 → 0 < (α.1 (C(w) H)).re) :
    let ρ : Module.Dual ℂ h := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
      (fun α : h.root ↦ 0 < (α.1 H).re), (P).root α
    ρ.comp (C(w)).toLinearMap = -ρ := by
  intro ρ
  let := (P).indexNeg
  let s : Finset h.root := Finset.univ.filter (fun α : h.root ↦ 0 < (α.1 H).re)
  let σ := w.1.indexEquiv.trans (Function.Involutive.toPerm (fun α : h.root ↦ -α) neg_neg)
  have hσ (α : h.root) (Y : h) : ((P).root (σ α)) Y = -((P).root α) (C(w) Y) := by
    change ((P).root (-w.1.indexEquiv α)) Y = _
    rw [root_eval_neg h, weyl_root_eval h]
  have hmem (α : h.root) : α ∈ s ↔ σ α ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    change 0 < (((P).root α) H).re ↔ 0 < (((P).root (σ α)) H).re
    rw [hσ, Complex.neg_re, neg_pos]
    constructor
    · intro hp
      by_contra! hn
      have hne : (α.1 (C(w) H)).re ≠ 0 := by
        change (((P).root α) (C(w) H)).re ≠ 0
        rw [← weyl_root_eval h]
        exact hreg (w.1.indexEquiv α)
      have he := lt_of_le_of_ne hn hne.symm
      exact (not_lt_of_ge (le_of_lt hp))
        ((root_positive_at_opposite_weyl_iff h H hreg w hw α).mp he)
    · intro hn
      by_contra! hp
      have ha := lt_of_le_of_ne hp (hreg α)
      exact (not_lt_of_ge (le_of_lt (hw α ha))) hn
  ext Y
  change ((1 / 2 : ℂ) • ∑ α ∈ s, (P).root α) (C(w) Y) =
    (-((1 / 2 : ℂ) • ∑ α ∈ s, (P).root α)) Y
  simp only [LinearMap.smul_apply, ← smul_neg, ← Finset.sum_neg_distrib, LinearMap.sum_apply,
    LinearMap.neg_apply]
  congr 1
  apply Finset.sum_equiv σ hmem
  intro α _
  rw [hσ, neg_neg]

end Langlands.RealCoveringGroups
