import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitVariables

/-! # Descent from a minimal representative by transverse reflections -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  {b : P.Base} {J : Set ι} {ζ : X}

local notation "D" => (Dual ℝ X × Dual ℝ X)

set_option maxHeartbeats 850000 in
/-- The shortest representative can be removed without reflecting
at a direction in which the slope is fixed.

Blueprint: unitary_shimura.slope_descent
-/
theorem slope_descent (h : IsParabolicallyPositive P b J (P.toLinearMap ζ))
    (R : (D → ℂ) → X → Prop)
    (hs : ∀ i : b.support, ∀ c a, RootPairing.weylGroup.ofIdx P i • a ≠ a → R c a →
      R (fun y ↦ c (splitPull P (RootPairing.weylGroup.ofIdx P i) y))
        (RootPairing.weylGroup.ofIdx P i • a))
    {w : P.weylGroup}
    (hw : ∀ i ∈ inversions P b w, P.coroot i ∉ Submodule.span ℝ (P.coroot '' J))
    (c : D → ℂ) (hc : R c (w • ζ)) :
    ∃ C, R C ζ ∧ ∀ y, C (splitPull P w y) = c y := by
  obtain ⟨l,rfl,hl⟩ := exists_word_length_eq_inversion_count P b w
  have hpos := h.factor l hl.symm hw
  clear hw hl
  induction l generalizing c with
  | nil =>
    change R c ((1 : P.weylGroup) • ζ) at hc
    rw [one_smul] at hc
    exact ⟨c,hc,fun y ↦ congrArg c (splitPull_one P y)⟩
  | cons i l ih =>
    let v := wordProd P b l
    let s := RootPairing.weylGroup.ofIdx P i
    have h₁ : 0 < P.coroot' i (v • ζ) := by
      have he := P.coroot'_weylGroupToPerm_smul v (P.weylGroupToPerm v⁻¹ i) ζ
      simp only [map_inv,Equiv.Perm.inv_def,Equiv.apply_symm_apply] at he
      rw [he]
      exact hpos (i,P.weylGroupToPerm v⁻¹ i) List.mem_cons_self
    have h₂ : s • v • ζ ≠ v • ζ := by
      change P.reflection i (v • ζ) ≠ v • ζ
      rw [P.reflection_apply,ne_eq,sub_eq_self]
      exact smul_ne_zero h₁.ne' (P.ne_zero i)
    have h₃ : s • (s * v) • ζ = v • ζ := by
      rw [← mul_smul,← mul_assoc,RootPairing.weylGroup.ofIdx_mul_self,one_mul]
    have h₄ : s • (s * v) • ζ ≠ (s * v) • ζ := by
      rw [h₃,mul_smul]
      exact Ne.symm h₂
    rw [wordProd_cons] at hc ⊢
    have h₅ := hs i c ((s * v) • ζ) h₄ hc
    change R (fun y ↦ c (splitPull P s y)) (s • (s * v) • ζ) at h₅
    rw [h₃] at h₅
    have ht : ∀ f ∈ reducedWeylFactors P b l, 0 < P.toLinearMap ζ (P.coroot f.2) :=
      fun f hf ↦ hpos f (List.mem_cons.mpr (Or.inr hf))
    obtain ⟨C,hC,he⟩ := ih (c := fun y ↦ c (splitPull P s y)) h₅ ht
    refine ⟨C,hC,fun y ↦ ?_⟩
    rw [splitPull_mul,he,← splitPull_mul,RootPairing.weylGroup.ofIdx_mul_self,splitPull_one]

end Langlands.RealCoveringGroups.StandardIntegral
