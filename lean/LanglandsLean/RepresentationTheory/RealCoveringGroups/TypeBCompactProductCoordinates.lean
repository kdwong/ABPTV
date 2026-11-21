import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCompactProductNormalized
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverBaseEquivalence

/-! The compact product comparison in the paired coordinates of type B. -/

noncomputable section

open Matrix RealCoveringGroup Topology
open scoped Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {L R E K : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [PathConnectedSpace E] [T2Space E]
  [Group K]

local notation "SO[" I "]" => Matrix.specialOrthogonalGroup I ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The compact product comparison is compatible with paired
coordinates and with either overall orientation of each root curve. -/
theorem exists_typeB_coverCompact_product_of_paired_turns {m : ℕ} (hm : 1 ≤ m)
    {V : Type*} [Fintype V] [DecidableEq V]
    (CL : AlgebraicDoubleCover SO[Unit ⊕ Fin (m + 1)] L)
    (CR : AlgebraicDoubleCover SO[Fin (m + 1)] R)
    (hL : IsCoveringMap (CL.proj : L → _)) (hR : IsCoveringMap (CR.proj : R → _))
    (p : E →* (SO[Unit ⊕ Fin (m + 1)] × SO[Fin (m + 1)]))
    (hp : IsCoveringMap (p : E → _)) (hs : Function.Surjective p)
    (q : E →* K) (z : E) (hz : z ≠ 1) (hz₂ : z * z = 1) (hqz : q z = 1)
    (e₁ e₀ : Fin 2 ⊕ (Unit ⊕ V) ≃ Unit ⊕ Fin (m + 1))
    (f : Fin 2 ⊕ V ≃ Fin (m + 1))
    (c₀ c₁ c₂ : ℝ → E)
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (h₀ : c₀ 0 = 1) (h₁ : c₁ 0 = 1) (h₂ : c₂ 0 = 1)
    (ha₀ : ∀ x y, c₀ (x + y) = c₀ x * c₀ y)
    (ha₁ : ∀ x y, c₁ (x + y) = c₁ x * c₁ y)
    (ha₂ : ∀ x y, c₂ (x + y) = c₂ x * c₂ y)
    (u₀ u₁ u₂ : ℝ)
    (hu₀ : u₀ = 1 ∨ u₀ = -1) (hu₁ : u₁ = 1 ∨ u₁ = -1) (hu₂ : u₂ = 1 ∨ u₂ = -1)
    (hproj₀ : ∀ t, p (c₀ t) = (typeACompactPlaneRotation e₀ (2 * (u₀ * t)), 1))
    (hproj₁ : ∀ t, p (c₁ t) =
      (typeACompactPlaneRotation e₁ (u₁ * t), typeACompactPlaneRotation f (u₁ * t)))
    (hproj₂ : ∀ t, p (c₂ t) =
      (typeACompactPlaneRotation e₁ (u₂ * t), typeACompactPlaneRotation f (-(u₂ * t))))
    (hshort : q (c₀ Real.pi) ≠ 1) (hper₀ : c₀ (2 * Real.pi) = 1)
    (hper₁ : c₁ (2 * Real.pi) = z) (hper₂ : c₂ (2 * Real.pi) = z) :
    ∃ e : (L × R) ≃ₜ* E,
      (∀ xy, p (e xy) = (CL.proj xy.1, CR.proj xy.2)) ∧
      e (CL.z, 1) = c₀ Real.pi ∧ e (CL.z, CR.z) = z := by
  classical
  let s : Unit ⊕ Fin (m + 1) ≃ Fin (m + 2) :=
    Fintype.equivFinOfCardEq (by simp; omega)
  let B := specialOrthogonalReindex s
  let CL' := doubleCoverOfBaseEquiv CL B.toMulEquiv
  let b : (SO[Unit ⊕ Fin (m + 1)] × SO[Fin (m + 1)]) ≃ₜ*
      (SO[Fin (m + 2)] × SO[Fin (m + 1)]) :=
    ⟨B.toMulEquiv.prodCongr (MulEquiv.refl _),
      (B.continuous.comp continuous_fst).prodMk continuous_snd,
      (B.symm.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let p' := b.toMulEquiv.toMonoidHom.comp p
  have hp' : IsCoveringMap (p' : E → _) := hp.homeomorph_comp b.toHomeomorph
  have hL' : IsCoveringMap (CL'.proj : L → _) := hL.homeomorph_comp B.toHomeomorph
  let vL : Fin (Fintype.card (Fin (m + 2)) - 2) ≃ Unit ⊕ V :=
    (Fintype.equivFinOfCardEq (α := Unit ⊕ V) (by
      have h := Fintype.card_congr (e₀.trans s)
      simp at h ⊢
      omega)).symm
  let vR : Fin (Fintype.card (Fin (m + 1)) - 2) ≃ V :=
    (Fintype.equivFinOfCardEq (α := V) (by
      have h := Fintype.card_congr f
      simp at h ⊢
      omega)).symm
  let E₀ := (Equiv.sumCongr (Equiv.refl (Fin 2)) vL).trans (e₀.trans s)
  let E₁ := (Equiv.sumCongr (Equiv.refl (Fin 2)) vL).trans (e₁.trans s)
  let F := (Equiv.sumCongr (Equiv.refl (Fin 2)) vR).trans f
  have hL₀ (t : ℝ) : B (typeACompactPlaneRotation e₀ t) = typeACompactPlaneRotation E₀ t :=
    (specialOrthogonalReindex_planeRotation s e₀ t).trans
      (typeACompactPlaneRotation_reindex_complement vL (e₀.trans s) t).symm
  have hL₁ (t : ℝ) : B (typeACompactPlaneRotation e₁ t) = typeACompactPlaneRotation E₁ t :=
    (specialOrthogonalReindex_planeRotation s e₁ t).trans
      (typeACompactPlaneRotation_reindex_complement vL (e₁.trans s) t).symm
  have hR' (t : ℝ) : typeACompactPlaneRotation f t = typeACompactPlaneRotation F t :=
    (typeACompactPlaneRotation_reindex_complement vR f t).symm
  have hsign (u : ℝ) (h : u = 1 ∨ u = -1) (t : ℝ) : u * (u * t) = t := by
    rcases h with rfl | rfl <;> simp
  have hinv (c : ℝ → E) (hc : c 0 = 1) (ha : ∀ s t, c (s + t) = c s * c t) (t : ℝ) :
      c (-t) = (c t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← ha, neg_add_cancel, hc]
  have hhalf₀ : c₀ (u₀ * Real.pi) = c₀ Real.pi := by
    rcases hu₀ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, hinv c₀ h₀ ha₀]
      apply (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← ha₀, ← two_mul, hper₀]
  have hfull (c : ℝ → E) (hc : c 0 = 1) (ha : ∀ s t, c (s + t) = c s * c t)
      (u : ℝ) (hu : u = 1 ∨ u = -1) (hper : c (2 * Real.pi) = z) :
      c (u * (2 * Real.pi)) = z := by
    rcases hu with rfl | rfl
    · rwa [one_mul]
    · rw [neg_one_mul, hinv c hc ha, hper]
      exact (eq_inv_of_mul_eq_one_left hz₂).symm
  let d₀ t := c₀ (u₀ * t)
  let d₁ t := c₁ (u₁ * t)
  let d₂ t := c₂ (u₂ * t)
  have hd₀ (t : ℝ) : p' (d₀ t) = (typeACompactPlaneRotation E₀ (2 * t), 1) := by
    change b (p (c₀ (u₀ * t))) = _
    rw [hproj₀, hsign u₀ hu₀]
    exact Prod.ext (hL₀ _) rfl
  have hd₁ (t : ℝ) : p' (d₁ t) = (typeACompactPlaneRotation E₁ t, typeACompactPlaneRotation F t) := by
    change b (p (c₁ (u₁ * t))) = _
    rw [hproj₁, hsign u₁ hu₁]
    exact Prod.ext (hL₁ _) (hR' _)
  have hd₂ (t : ℝ) : p' (d₂ t) = (typeACompactPlaneRotation E₁ t, typeACompactPlaneRotation F (-t)) := by
    change b (p (c₂ (u₂ * t))) = _
    rw [hproj₂, hsign u₂ hu₂]
    exact Prod.ext (hL₁ _) (hR' _)
  obtain ⟨e, he, hshort', hlong'⟩ := exists_typeB_coverCompact_product_of_normalized_turns hm
    CL' CR hL' hR p' hp' (b.surjective.comp hs) q z hz hqz E₁ E₀ F d₀ d₁ d₂
    (hc₀.comp (continuous_const.mul continuous_id))
    (hc₁.comp (continuous_const.mul continuous_id))
    (hc₂.comp (continuous_const.mul continuous_id))
    (by simpa [d₀]) (by simpa [d₁]) (by simpa [d₂])
    (fun s t ↦ by simp only [d₁, mul_add, ha₁])
    (fun s t ↦ by simp only [d₂, mul_add, ha₂])
    hd₀ hd₁ hd₂ (by simpa only [d₀, hhalf₀] using hshort)
    (hfull c₁ h₁ ha₁ u₁ hu₁ hper₁) (hfull c₂ h₂ ha₂ u₂ hu₂ hper₂)
  refine ⟨e, fun xy ↦ b.injective (he xy), ?_, hlong'⟩
  exact hshort'.trans hhalf₀

end Langlands.RealCoveringGroups
