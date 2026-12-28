import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylLeviChamber

/-! # The shortest Weyl translate into the dominant chamber -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] (b : P.Base)

omit [P.IsRootSystem] [P.flip.IsReduced] in
/-- Positive-root signs determine the entire Weyl element.

Blueprint: unitary_shimura.dominant_shortest
-/
theorem weyl_eq_of_signs (w v : P.weylGroup)
    (h : ∀ i, b.IsPos i → (b.IsPos (P.weylGroupToPerm w i) ↔ b.IsPos (P.weylGroupToPerm v i))) :
    w = v := by
  let := P.indexNeg
  have he (i : ι) : b.IsPos (P.weylGroupToPerm w i) ↔ b.IsPos (P.weylGroupToPerm v i) := by
    by_cases hi : b.IsPos i
    · exact h i hi
    have hm := h (-i) ((Base.IsPos.neg_iff_not b _).mpr hi)
    rw [P.weylGroupToPerm_neg,P.weylGroupToPerm_neg,Base.IsPos.neg_iff_not,
      Base.IsPos.neg_iff_not] at hm
    exact not_iff_not.mp hm
  apply mul_inv_eq_one.mp
  apply TauCeti.eq_one_of_mapsTo_posRoots (P := P) (b := b)
  intro i hi
  rw [mem_posRoots,map_mul,Equiv.Perm.mul_apply,he,← Equiv.Perm.mul_apply,← map_mul,
    mul_inv_cancel,map_one,Equiv.Perm.one_apply]
  exact hi

set_option maxHeartbeats 760000 in
/-- At a singular weight the minimizing translate inverts precisely
the positive roots with strictly negative coroot evaluation.

Blueprint: unitary_shimura.dominant_shortest
-/
theorem shortest_dominant (y : X) :
    ∃ w : P.weylGroup, (∀ j : b.support, 0 ≤ P.toLinearMap (w • y) (P.coroot j)) ∧
      ∀ i, b.IsPos i → (¬ b.IsPos (P.weylGroupToPerm w i) ↔ P.toLinearMap y (P.coroot i) < 0) := by
  classical
  let := P.indexNeg
  let : Finite P.weylGroup := RootPairing.finite_weylGroup P
  let h : X →ₗ[ℝ] ℝ := b.toWeightBasis.constr ℝ fun _ ↦ 1
  have hh (j : b.support) : h (P.root j) = 1 := by
    rw [← b.toWeightBasis_apply j]
    exact Module.Basis.constr_basis _ _ _ _
  obtain ⟨g,hg⟩ := Finite.exists_max (fun w : P.weylGroup ↦ h (w • y))
  let S := {w : P.weylGroup | h (w • y) = h (g • y)}
  have : Nonempty S := ⟨⟨g,rfl⟩⟩
  obtain ⟨⟨w,hw⟩,hw'⟩ := Finite.exists_min (fun w : S ↦ (inversions P b w.val).ncard)
  change h (w • y) = h (g • y) at hw
  have hd (j : b.support) : 0 ≤ P.toLinearMap (w • y) (P.coroot j) := by
    have ht := hg (RootPairing.weylGroup.ofIdx P j * w)
    rw [← hw,mul_smul,RootPairing.weylGroup.ofIdx_smul,RootPairing.Equiv.reflection_smul,
      P.reflection_apply,map_sub,map_smul h (P.coroot' j (w • y)),hh,smul_eq_mul,mul_one] at ht
    change h (w • y) - P.toLinearMap (w • y) (P.coroot j) ≤ h (w • y) at ht
    linarith only [ht]
  refine ⟨w,hd,fun i hi ↦ ?_⟩
  have hp : P.toLinearMap (w • y) (P.coroot (P.weylGroupToPerm w i)) =
      P.toLinearMap y (P.coroot i) := P.coroot'_weylGroupToPerm_smul w i y
  constructor
  · intro hn
    have hle : P.toLinearMap y (P.coroot i) ≤ 0 := by
      rw [← hp]
      exact le_of_not_gt (fun he ↦ hn (isPos_of_positive_dominant_coroot_pairing P b _ hd _ he))
    refine lt_of_le_of_ne hle fun hz ↦ ?_
    let v := w * RootPairing.weylGroup.ofIdx P i
    have hv : v ∈ S := by
      change h ((w * RootPairing.weylGroup.ofIdx P i) • y) = _
      rw [mul_smul,MulAction.mem_stabilizer_iff.mp (reflection_mem_stabilizer_of_coroot_pairing_zero
        P y i hz),hw]
    have hpos : b.IsPos (P.weylGroupToPerm v i) := by
      unfold v
      rw [P.weylGroupToPerm_mul_ofIdx_apply,← RootPairing.indexNeg_neg,
        P.weylGroupToPerm_neg,Base.IsPos.neg_iff_not]
      exact hn
    have ht := inversion_count_lt_mul_reflection_of_positive P b v i hi hpos
    unfold v at ht
    rw [mul_assoc,RootPairing.weylGroup.ofIdx_mul_self,mul_one] at ht
    exact (not_lt.mpr (hw' ⟨v,hv⟩)) ht
  · exact fun h₀ hpos ↦ (not_lt.mpr (nonneg_coroot_pairing_of_positive P b _ hd hpos))
      (hp.trans_lt h₀)

end Langlands.RealCoveringGroups.StandardIntegral
