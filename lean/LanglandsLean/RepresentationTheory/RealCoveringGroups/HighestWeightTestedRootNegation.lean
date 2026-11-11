import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightTestedRoots

/-!
# Negation of the literal original tested roots and coroots

Home node: unitary_shimura.highest_weight_tested_root_negation.
The original root predicates, root spaces, canonical lengths, and canonical
Lie coroots are retained. Draft: verification is deferred.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Module
open scoped Classical

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [IsKilling ℂ L] (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra]
  (Θ : L ≃ₗ⁅ℂ⁆ L) (hmap : b.map Θ.toLieHom = b)

include hmap in
private theorem rootSpace_sign_neg (α : b.root) (ε : ℂ)
    (hε : ε = 1 ∨ ε = -1)
    (hs : ∀ X ∈ rootSpace b (α.1 : b → ℂ), Θ X = ε • X) :
    ∀ Y ∈ rootSpace b (-(α.1 : b → ℂ)), Θ Y = ε • Y := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hΘb (H : b) : Θ (H : L) ∈ b := by
    have hmem : Θ (H : L) ∈ b.map Θ.toLieHom := ⟨H, H.property, rfl⟩
    exact Eq.mp (congrArg (fun S : LieSubalgebra ℂ L ↦ Θ (H : L) ∈ S) hmap) hmem
  have hΘib (H : b) : Θ.symm (H : L) ∈ b := by
    have hH : (H : L) ∈ b.map Θ.toLieHom := hmap.symm ▸ H.property
    obtain ⟨X, hX, h⟩ := hH
    change Θ X = (H : L) at h
    have hx : Θ.symm (H : L) = X := by rw [← h, Θ.symm_apply_apply]
    rwa [hx]
  obtain ⟨H, E, F, ht, hE, hF⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (b.isNonZero_coe_root α)
  have hαΘ (X : b) : α.1 ⟨Θ (X : L), hΘb X⟩ = α.1 X := by
    have hv : ⁅(X : L), E⁆ = α.1 X • E :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hE X
    have hvΘ : ⁅Θ (X : L), E⁆ = α.1 ⟨Θ (X : L), hΘb X⟩ • E :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hE ⟨Θ (X : L), hΘb X⟩
    have h := congrArg Θ hv
    rw [Θ.map_lie, map_smul, hs E hE, lie_smul,
      hvΘ, smul_smul, smul_smul] at h
    have hc := smul_left_injective ℂ ht.e_ne_zero h
    apply mul_left_cancel₀ hε0
    simpa only [mul_comm] using hc
  have hΘF : Θ F ∈ rootSpace b (-(α.1 : b → ℂ)) := by
    apply (Langlands.RootData.mem_lieRootSpace_iff b _ (Θ F)).mpr
    intro X
    let X' : b := ⟨Θ.symm (X : L), hΘib X⟩
    have hv : ⁅(X' : L), F⁆ = (-(α.1 : b → ℂ)) X' • F :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hF X'
    have h := congrArg Θ hv
    have hα : α.1 X' = α.1 X := by
      have heq : (⟨Θ (X' : L), hΘb X'⟩ : b) = X :=
        Subtype.ext (Θ.apply_symm_apply (X : L))
      simpa only [heq] using (hαΘ X').symm
    simpa only [Θ.map_lie, map_smul, X', Θ.apply_symm_apply,
      Pi.neg_apply, hα] using h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨F, hF⟩
    (fun hz ↦ ht.f_ne_zero (congrArg
      (fun Z : rootSpace b (-(α.1 : b → ℂ)) ↦ (Z : L)) hz))).mp
      (IsKilling.finrank_rootSpace_eq_one (-α.1) (b.isNonZero_coe_root α).neg)
        (⟨Θ F, hΘF⟩ : rootSpace b (-(α.1 : b → ℂ)))
  have hc' : Θ F = c • F :=
    (congrArg (fun X : rootSpace b (-(α.1 : b → ℂ)) ↦ (X : L)) hc).symm
  have hB : killingForm ℂ L E F ≠ 0 := by
    intro hz
    have h := IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg hE hF
    rw [hz, zero_smul] at h
    exact ht.h_ne_zero (ht.lie_e_f.symm.trans h)
  have hpair := LieAlgebra.killingForm_of_equiv_apply Θ E F
  simp only [hs E hE, hc', map_smul, LinearMap.smul_apply, smul_eq_mul] at hpair
  have hec : ε * c = 1 := by
    apply mul_right_cancel₀ hB
    simpa only [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm, one_mul] using hpair
  have hcε : c = ε := by
    calc
      c = 1 * c := (one_mul c).symm
      _ = (ε * ε) * c := by rw [hεsq]
      _ = ε * (ε * c) := mul_assoc _ _ _
      _ = ε := by rw [hec, mul_one]
  intro Y hY
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' ⟨F, hF⟩
    (fun hz ↦ ht.f_ne_zero (congrArg
      (fun Z : rootSpace b (-(α.1 : b → ℂ)) ↦ (Z : L)) hz))).mp
      (IsKilling.finrank_rootSpace_eq_one (-α.1) (b.isNonZero_coe_root α).neg)
        (⟨Y, hY⟩ : rootSpace b (-(α.1 : b → ℂ)))
  have hY' : a • F = Y :=
    congrArg (fun X : rootSpace b (-(α.1 : b → ℂ)) ↦ (X : L)) ha
  rw [← hY', map_smul, hc', hcε, smul_comm]

private def oppositeRoot (α : b.root) : b.root :=
  ⟨-α.1, by simpa only [LieSubalgebra.root, Finset.mem_filter,
    Finset.mem_univ, true_and] using (b.isNonZero_coe_root α).neg⟩

private theorem rootLength_opposite (α : b.root) :
    ((IsKilling.rootSystem b).posRootForm ℤ).rootLength (oppositeRoot b α) =
      ((IsKilling.rootSystem b).posRootForm ℤ).rootLength α := by
  let P := IsKilling.rootSystem b
  let B := P.posRootForm ℤ
  apply (FaithfulSMul.algebraMap_injective ℤ ℂ)
  rw [B.algebraMap_rootLength, B.algebraMap_rootLength]
  change B.form (-P.root α) (-P.root α) = B.form (P.root α) (P.root α)
  simp

include hmap in
private theorem signs_opposite (α : b.root) :
    (IsCompactImaginaryRoot b Θ α →
      IsCompactImaginaryRoot b Θ (oppositeRoot b α)) ∧
    (IsNoncompactImaginaryRoot b Θ α →
      IsNoncompactImaginaryRoot b Θ (oppositeRoot b α)) := by
  constructor
  · intro h
    apply (isCompactImaginaryRoot_iff_rootSpace_sign b Θ _).mpr
    simpa only [oppositeRoot, Weight.coe_neg, one_smul] using
      rootSpace_sign_neg b Θ hmap α 1 (Or.inl rfl)
        (by simpa only [one_smul] using h.2)
  · intro h
    apply (isNoncompactImaginaryRoot_iff_rootSpace_sign b Θ _).mpr
    simpa only [oppositeRoot, Weight.coe_neg, neg_one_smul] using
      rootSpace_sign_neg b Θ hmap α (-1) (Or.inr rfl)
        (by simpa only [neg_one_smul] using h.2)

include hmap in
/-- The literal component test roots include the opposite root, with
the same compact or noncompact sign and the same strict length condition.

Blueprint: unitary_shimura.highest_weight_tested_root_negation
-/
theorem exists_opposite_mem_levelRootSet (Δ : (IsKilling.rootSystem b).Base)
    (α : b.root) (hα : α ∈ levelRootSet b Θ Δ) :
    ∃ β ∈ levelRootSet b Θ Δ, (β.1 : b → ℂ) = -(α.1 : b → ℂ) := by
  refine ⟨oppositeRoot b α, ?_, rfl⟩
  have hs := signs_opposite b Θ hmap α
  have hℓ := rootLength_opposite b α
  unfold levelRootSet at hα ⊢
  split_ifs at hα ⊢ with hex
  · exact hs.2 hα
  · rcases hα with ⟨hc, hmax⟩ | ⟨hc, γ, hshort⟩
    · exact Or.inl ⟨hs.2 hc, by simpa only [hℓ] using hmax⟩
    · exact Or.inr ⟨hs.1 hc, γ, by simpa only [hℓ] using hshort⟩

include hmap in
/-- Negation preserves the original canonical component coroot set.

Blueprint: unitary_shimura.highest_weight_tested_root_negation
-/
theorem neg_mem_levelCorootSet (Δ : (IsKilling.rootSystem b).Base)
    (X : L) (hX : X ∈ levelCorootSet b Θ Δ) :
    -X ∈ levelCorootSet b Θ Δ := by
  obtain ⟨α, hα, rfl⟩ := hX
  obtain ⟨β, hβ, hβeq⟩ := exists_opposite_mem_levelRootSet b Θ hmap Δ α hα
  refine ⟨β, hβ, ?_⟩
  have hβ' : β.1 = -α.1 := Weight.ext fun H ↦ congrFun hβeq H
  simpa only [hβ', IsKilling.coroot_neg] using
    (show ((-(IsKilling.coroot α.1) : b) : L) = -((IsKilling.coroot α.1 : b) : L)
      from rfl)

end Langlands.RealCoveringGroups
