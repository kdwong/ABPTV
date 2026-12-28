import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.DominantShortest

/-! # Minimal representatives of a restricted slope -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.IsParabolicallyPositive

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  {b : P.Base} {J : Set ι} {ζ : X}

set_option maxHeartbeats 530000 in
/-- Select a representative preserving positivity on the Levi subsystem.

Blueprint: unitary_shimura.shortest_slope
-/
theorem shortest_slope (h : IsParabolicallyPositive P b J (P.toLinearMap ζ))
    (v : P.weylGroup) :
    ∃ w : P.weylGroup, w • ζ = v • ζ ∧
      ∀ i ∈ inversions P b w, P.coroot i ∉ Submodule.span ℝ (P.coroot '' J) := by
  classical
  let := P.indexNeg
  let : Finite P.weylGroup := RootPairing.finite_weylGroup P
  let S := {w : P.weylGroup | w • ζ = v • ζ}
  have : Nonempty S := ⟨⟨v,rfl⟩⟩
  obtain ⟨⟨w,hw⟩,hm⟩ := Finite.exists_min (fun w : S ↦ (inversions P b w.val).ncard)
  refine ⟨w,hw,?_⟩
  rintro i ⟨hi,hneg⟩ hspan
  have hz := (h.zero_iff hi).mpr hspan
  let u := w * RootPairing.weylGroup.ofIdx P i
  have hu : u ∈ S := by
    change (w * RootPairing.weylGroup.ofIdx P i) • ζ = v • ζ
    rw [mul_smul,MulAction.mem_stabilizer_iff.mp
      (reflection_mem_stabilizer_of_coroot_pairing_zero P ζ i hz)]
    exact hw
  have hp : b.IsPos (P.weylGroupToPerm u i) := by
    unfold u
    rw [P.weylGroupToPerm_mul_ofIdx_apply,← RootPairing.indexNeg_neg,
      P.weylGroupToPerm_neg,Base.IsPos.neg_iff_not]
    exact hneg
  have ht := inversion_count_lt_mul_reflection_of_positive P b u i hi hp
  unfold u at ht
  rw [mul_assoc,RootPairing.weylGroup.ofIdx_mul_self,mul_one] at ht
  exact (not_lt.mpr (hm ⟨u,hu⟩)) ht

end Langlands.RealCoveringGroups.IsParabolicallyPositive
