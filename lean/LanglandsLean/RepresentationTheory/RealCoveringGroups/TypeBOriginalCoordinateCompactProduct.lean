import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankTwoRightCoverLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankTwoSpinCircle
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalFactorCoverLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRootTurnCompactComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRootLengthCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalProjectedRootRotations

/-! The compact product in the paired coordinates of the original
covered group of type B. -/

noncomputable section

namespace Langlands.RealCoveringGroups

section
open Matrix RealCoveringGroup Topology
open scoped SpecialOrthogonalCayley Manifold ContDiff Matrix.Norms.Operator
attribute [local instance] LieRing.ofAssociativeRing
variable {L R E K : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [PathConnectedSpace E] [T2Space E]
  [Group K]
local notation "SO[" j "]" => Matrix.specialOrthogonalGroup (Fin j) ℝ
local notation "S[" k "]" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin k) ℝ)
local notation "Plane[" j "]" => (Fin 2 ⊕ Fin (Fintype.card (Fin j) - 2)) ≃ Fin j

private theorem compactSpace_of_specialOrthogonal_doubleCover {j : ℕ}
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (C : AlgebraicDoubleCover SO[j] H) (hp : IsCoveringMap (C.proj : H → SO[j])) :
    CompactSpace H := by
  let : Finite C.proj.ker := proj_ker_finite C
  let : CompactSpace SO[j] := compactSpace_standardSpecialOrthogonal
  apply isCompact_univ_iff.mp
  simpa using (isProperMap_of_covering_finite_ker C.proj C.surjective hp).isCompact_preimage
    (isCompact_univ : IsCompact (Set.univ : Set SO[j]))

/-- The covering compact group of type $B_{m+1}$ is the product of its
definite covers. The matrix projection and the scalar images are
determined by the short half turn and long full turn. -/
theorem exists_typeB_coverCompact_product_of_normalized_turns {m : ℕ} (hm : 1 ≤ m)
    (SL : AlgebraicDoubleCover SO[m + 2] L) (SR : AlgebraicDoubleCover SO[m + 1] R)
    (hSL : IsCoveringMap (SL.proj : L → SO[m + 2]))
    (hSR : IsCoveringMap (SR.proj : R → SO[m + 1]))
    (p : E →* (SO[m + 2] × SO[m + 1])) (hp : IsCoveringMap (p : E → _))
    (hps : Function.Surjective p)
    (q : E →* K) (z : E) (hz : z ≠ 1) (hqz : q z = 1)
    (eL eS : Plane[m + 2]) (eR : Plane[m + 1])
    (cS cPlus cMinus : ℝ → E)
    (hcs : Continuous cS) (hcp : Continuous cPlus) (hcm : Continuous cMinus)
    (hcs0 : cS 0 = 1) (hcp0 : cPlus 0 = 1) (hcm0 : cMinus 0 = 1)
    (hcpadd : ∀ s t, cPlus (s + t) = cPlus s * cPlus t)
    (hcmadd : ∀ s t, cMinus (s + t) = cMinus s * cMinus t)
    (hcsproj : ∀ t, p (cS t) = (typeACompactPlaneRotation eS (2 * t), 1))
    (hcpproj : ∀ t, p (cPlus t) =
      (typeACompactPlaneRotation eL t, typeACompactPlaneRotation eR t))
    (hcmproj : ∀ t, p (cMinus t) =
      (typeACompactPlaneRotation eL t, typeACompactPlaneRotation eR (-t)))
    (hshort : q (cS Real.pi) ≠ 1)
    (hlong : cPlus (2 * Real.pi) = z) (hlong' : cMinus (2 * Real.pi) = z) :
    ∃ e : (L × R) ≃ₜ* E,
      (∀ xy, p (e xy) = (SL.proj xy.1, SR.proj xy.2)) ∧
      e (SL.z, 1) = cS Real.pi ∧ e (SL.z, SR.z) = z := by
  let : CompactSpace L := compactSpace_of_specialOrthogonal_doubleCover SL hSL
  let : CompactSpace R := compactSpace_of_specialOrthogonal_doubleCover SR hSR
  let : LocallyPathConnectedSpace SO[m + 2] := ChartedSpace.locallyPathConnectedSpace ↥S[m + 2] _
  let : LocallyPathConnectedSpace SO[m + 1] := ChartedSpace.locallyPathConnectedSpace ↥S[m + 1] _
  let : IsTopologicalGroup SO[m + 2] := topologicalGroup_of_lieGroup 𝓘(ℝ, ↥S[m + 2]) ∞
  let : IsTopologicalGroup SO[m + 1] := topologicalGroup_of_lieGroup 𝓘(ℝ, ↥S[m + 1]) ∞
  let : LocallyPathConnectedSpace L := DoubleCoverDifference.locallyPathConnectedSpace_of_cover hSL
  let : LocallyPathConnectedSpace R := DoubleCoverDifference.locallyPathConnectedSpace_of_cover hSR
  obtain ⟨fL, hfL, hfLproj⟩ := exists_coverLift_of_doubleCover_of_small_covering_kernels
    SL hSL (fun s hs hss ↦ by
      obtain ⟨a, _, _, ha⟩ :=
        exists_ker_specialOrthogonal_cover_eq_one_or_fullTurn (n := m + 1) (by omega) s hs hss
      exact ⟨a, ha⟩) p hp hps ((MonoidHom.inl _ _).comp SL.proj)
    (hSL.continuous.prodMk continuous_const)
  have hfRexist : ∃ fR : R →* E, Continuous fR ∧ ∀ y, p (fR y) = (1, SR.proj y) := by
    by_cases h₁ : m = 1
    · subst m
      obtain ⟨hq, _, hfib⟩ := typeACoveredCompactPlaneRotation_fin_two SR hSR eR
      let γ := typeACoveredCompactPlaneRotation SR hSR eR
      exact exists_rankTwo_rightLift_of_opposite_rotations SR p hp
        (typeACompactPlaneRotation eL) (typeACompactPlaneRotation eR)
        (typeACompactPlaneRotation_add eL) (typeACompactPlaneRotation_add eR)
        (typeACompactPlaneRotation_zero eL) cPlus cMinus hcp hcm hcp0 hcm0
        hcpadd hcmadd hcpproj hcmproj (hlong.trans hlong'.symm)
        γ hq (typeACoveredCompactPlaneRotation_zero SR hSR eR)
        (typeACoveredCompactPlaneRotation_add SR hSR eR) hfib
        (typeACoveredCompactPlaneRotation_proj SR hSR eR)
    · obtain ⟨f, hf, hfproj⟩ := exists_coverLift_of_doubleCover_of_small_covering_kernels
        SR hSR (fun s hs hss ↦ by
          obtain ⟨a, _, _, ha⟩ :=
            exists_ker_specialOrthogonal_cover_eq_one_or_fullTurn (n := m) (by omega) s hs hss
          exact ⟨a, ha⟩) p hp hps ((MonoidHom.inr _ _).comp SR.proj)
        (continuous_const.prodMk hSR.continuous)
      exact ⟨f, hf, DFunLike.congr_fun hfproj⟩
  obtain ⟨fR, hfR, hfRproj⟩ := hfRexist
  let γS := typeACoveredCompactPlaneRotation SL hSL eS
  let γL := typeACoveredCompactPlaneRotation SL hSL eL
  let γR := typeACoveredCompactPlaneRotation SR hSR eR
  let uS (t : ℝ) := (γS (2 * t), (1 : R))
  let uL (t : ℝ) := (γL t, γR t)
  have huS : Continuous uS := (γS.continuous.comp (continuous_const.mul continuous_id)).prodMk
    continuous_const
  have huL : Continuous uL := γL.continuous.prodMk γR.continuous
  have huS0 : uS 0 = 1 := by simp [uS, γS]
  have huL0 : uL 0 = 1 := by simp [uL, γL, γR]
  have hS (t : ℝ) : p (cS t) = (SL.proj (uS t).1, SR.proj (uS t).2) := by
    rw [hcsproj]
    simp [uS, γS]
  have hL (t : ℝ) : p (cPlus t) = (SL.proj (uL t).1, SR.proj (uL t).2) := by
    rw [hcpproj]
    simp [uL, γL, γR]
  have huSπ : uS Real.pi = (SL.z, 1) :=
    Prod.ext (typeACoveredCompactPlaneRotation_two_pi_eq_z SL hSL eS) rfl
  have huLπ : uL (2 * Real.pi) = (SL.z, SR.z) :=
    Prod.ext (typeACoveredCompactPlaneRotation_two_pi_eq_z SL hSL eL)
      (typeACoveredCompactPlaneRotation_two_pi_eq_z SR hSR eR)
  exact exists_compactCover_equiv_of_short_and_long_turns SL SR hSL hSR p hp q z hz hqz
    fL fR hfL hfR (DFunLike.congr_fun hfLproj) hfRproj uS uL cS cPlus
    huS huL hcs hcp huS0 huL0 hcs0 hcp0 hS hL huSπ huLπ hshort hlong
end

section
open Matrix RealCoveringGroup Topology
open scoped Matrix.Norms.Operator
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
end

section
open Matrix Module RootPairing RealCoveringGroup
open Langlands.RootData
open scoped Matrix.Norms.Operator
variable {L R E K I V N : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [PathConnectedSpace E] [T2Space E]
  [Group K] [Fintype I] [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
local notation "SO[" J "]" => Matrix.specialOrthogonalGroup J ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The two paired reference rotations have nontrivial monodromy,
and the short reference rotation identifies the left scalar. -/
theorem exists_typeB_coverCompact_product_from_reference_roots {m : ℕ} (hm : 1 ≤ m)
    {U : Type*} [Fintype U] [DecidableEq U]
    (CL : AlgebraicDoubleCover SO[Unit ⊕ Fin (m + 1)] L)
    (CR : AlgebraicDoubleCover SO[Fin (m + 1)] R)
    (hL : IsCoveringMap (CL.proj : L → _)) (hR : IsCoveringMap (CR.proj : R → _))
    (p : E →* (SO[Unit ⊕ Fin (m + 1)] × SO[Fin (m + 1)]))
    (hp : IsCoveringMap (p : E → _)) (hps : Function.Surjective p)
    (q : E →* K) (z : E) (hz : z ≠ 1) (hz₂ : z * z = 1) (hqz : q z = 1)
    (P : RootPairing I ℝ V N) [P.IsRootSystem] [P.IsCrystallographic]
    (e : Basis (Fin (m + 1)) ℝ V) (hroots : Set.range P.root = rootSetB e)
    (γ : I → ℝ → E) (hc : ∀ a, Continuous (γ a)) (h₀ : ∀ a, γ a 0 = 1)
    (ha : ∀ a x y, γ a (x + y) = γ a x * γ a y)
    (hper : ∀ a,
      let M := ∀ b : I, (P.posRootForm ℤ).rootLength b ≤ (P.posRootForm ℤ).rootLength a
      (M → γ a (2 * Real.pi) = z) ∧ (¬ M → γ a (2 * Real.pi) = 1))
    (a₀ : I) (i₀ : Fin (m + 1)) (ha₀ : P.root a₀ = e i₀)
    (hshort : q (γ a₀ Real.pi) ≠ 1)
    (e₁ e₀ : Fin 2 ⊕ (Unit ⊕ U) ≃ Unit ⊕ Fin (m + 1))
    (f : Fin 2 ⊕ U ≃ Fin (m + 1))
    (hproj₀ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ t, p (γ a₀ t) = (typeACompactPlaneRotation e₀ (2 * (s * t)), 1))
    (hproj : ∀ d : ℝ, d = 1 ∨ d = -1 → ∃ a : I,
      (∃ (i j : Fin (m + 1)), i ≠ j ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        P.root a = e i + s • e j) ∧
      ∃ u : ℝ, (u = 1 ∨ u = -1) ∧
        ∀ t, p (γ a t) = (typeACompactPlaneRotation e₁ (u * t),
          typeACompactPlaneRotation f (d * (u * t)))) :
    ∃ E₀ : (L × R) ≃ₜ* E,
      (∀ x, p (E₀ x) = (CL.proj x.1, CR.proj x.2)) ∧
      E₀ (CL.z, 1) = γ a₀ Real.pi ∧ E₀ (CL.z, CR.z) = z := by
  obtain ⟨u₀, hu₀, v₀⟩ := hproj₀
  obtain ⟨a₁, hb₁, u₁, hu₁, v₁⟩ := hproj 1 (Or.inl rfl)
  obtain ⟨a₂, hb₂, u₂, hu₂, v₂⟩ := hproj (-1) (Or.inr rfl)
  have hmax (a : I) (h : ∃ (i j : Fin (m + 1)), i ≠ j ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ P.root a = e i + s • e j) :
      ∀ b : I, (P.posRootForm ℤ).rootLength b ≤ (P.posRootForm ℤ).rootLength a := by
    obtain ⟨i, j, hij, s, hs, he⟩ := h
    apply (typeB_rootLength_maximal_iff_of_rootSetB (by omega) P e hroots a).mpr
    exact ⟨i, j, hij, 1, s, Or.inl rfl, hs, by simpa only [one_smul] using he⟩
  exact exists_typeB_coverCompact_product_of_paired_turns hm CL CR hL hR p hp hps q z hz hz₂ hqz
    e₁ e₀ f (γ a₀) (γ a₁) (γ a₂) (hc a₀) (hc a₁) (hc a₂)
    (h₀ a₀) (h₀ a₁) (h₀ a₂) (ha a₀) (ha a₁) (ha a₂)
    u₀ u₁ u₂ hu₀ hu₁ hu₂ v₀
    (fun t ↦ by simpa only [one_mul] using v₁ t)
    (fun t ↦ by simpa only [neg_one_mul] using v₂ t)
    hshort ((hper a₀).2 (typeB_coordinate_root_not_maximal (by omega) P e hroots a₀ i₀ ha₀))
    ((hper a₁).1 (hmax a₁ hb₁)) ((hper a₂).1 (hmax a₂ hb₂))
end
open LieAlgebra LieAlgebra.Orthogonal LieModule Matrix Module RootPairing RealCoveringGroup
open Langlands.ClassicalAndExceptionalGroups Langlands.RootData
open scoped ContDiff Manifold Matrix.Norms.Operator
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan
variable {V E X H G L R : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] {I : ModelWithCorners ℝ V X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace H]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
local notation "𝔤" => GroupLieAlgebra I G
local notation "J[" m "]" => Fin (m + 1)
local notation "T[" m "]" => Unit ⊕ J[m]
local notation "M[" m "]" => Matrix (T[m] ⊕ J[m]) (T[m] ⊕ J[m]) ℝ
local notation "SO[" J "]" => Matrix.specialOrthogonalGroup J ℝ
attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7500000 in
/-- The compact product comparison for the given normalized root family.
The short reference root is chosen to have nontrivial projection in the
original group. The other two reference roots are long by their weights. -/
theorem exists_typeB_coverCompact_product_of_original_coordinates
    {m : ℕ} (hm : 1 ≤ m) [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB J[m] ℝ)]
    (C : AlgebraicDoubleCover G E) (hC : IsCoveringMap (C.proj : E → G))
    (θ : MulAut G) (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    {IK : ModelWithCorners ℝ H H}
    [ChartedSpace H (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
    [PathConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (γ : a.root → ℝ → C.preimage (cartanFixedSubgroup θ))
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := IK) a
      (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) θ hs hi α (φ α))
    (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := IK)
      (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) (φ α) (γ α))
    (f : G →* M[m]ˣ) (hf : ContMDiff I 𝓘(ℝ, M[m]) ∞ f)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' T[m] J[m] ℝ)
    (hd : ∀ v, matrixGroupLieDifferential f hf v = (d v : M[m]))
    (hθd : ∀ v, (d (mulAutDifferential θ hs hi v) : M[m]) = -(d v : M[m])ᵀ)
    (x : a ≃ₗ[ℝ] (J[m] → ℝ))
    (hx : ∀ v : a, (d (v : 𝔤) : M[m]) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x v))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x v))ᵀ 0)
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J[m] ℝ)).root)
    (hu : ∀ (α : a.root) (v : a), α.1 v = (u α).1 (typeBDiagonalLinearEquiv (-(x v))))
    (c : cartanFixedSubgroup θ →* (SO[T[m]] × SO[J[m]]))
    (hc : IsCoveringMap (c : _ → _)) (hcs : Function.Surjective c)
    (hblock : ∀ k : cartanFixedSubgroup θ, (f (k : G) : M[m]) = orthogonalProductBlockMatrix (c k))
    (CL : AlgebraicDoubleCover SO[T[m]] L) (CR : AlgebraicDoubleCover SO[J[m]] R)
    (hL : IsCoveringMap (CL.proj : L → _)) (hR : IsCoveringMap (CR.proj : R → _))
    (α₀ : a.root) (j₀ : J[m]) (hα₀ : ∀ v : a, α₀.1 v = x v j₀)
    (hshort : C.proj (γ α₀ Real.pi : E) ≠ 1)
    (hper : ∀ α,
      let B := (IsKilling.rootSystem a).posRootForm ℤ
      let M := ∀ β, B.rootLength β ≤ B.rootLength α
      (M → (γ α (2 * Real.pi) : E) = C.z) ∧ (¬ M → (γ α (2 * Real.pi) : E) = 1)) :
    let D := preimageCover C (cartanFixedSubgroup θ)
    ∃ e : (L × R) ≃ₜ* C.preimage (cartanFixedSubgroup θ),
      (∀ k, c (D.proj (e k)) = (CL.proj k.1, CR.proj k.2)) ∧
      e (CL.z, 1) = γ α₀ Real.pi ∧ e (CL.z, CR.z) = D.z := by
  classical
  intro D
  let p := c.comp D.proj
  have hps : Function.Surjective p := hcs.comp D.surjective
  have hp : IsCoveringMap (p : C.preimage (cartanFixedSubgroup θ) → _) :=
    LieGroups.isCoveringMap_hom_of_isLocalHomeomorph p
      (hc.isLocalHomeomorph.comp (preimage_proj_isCoveringMap C _ hC).isLocalHomeomorph) hps
  have hz : D.proj D.z = 1 := (D.kernel_iff D.z).mpr (Or.inr rfl)
  have hshort' : D.proj (γ α₀ Real.pi) ≠ 1 := fun h ↦ hshort (congrArg Subtype.val h)
  let Q := IsKilling.rootSystem a
  obtain ⟨b, hb, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights a x u hu
  have hα₀' : Q.root α₀ = b j₀ := LinearMap.ext (fun v ↦ (hα₀ v).trans (hb j₀ v).symm)
  have hother : ∃ j₁ : J[m], j₀ ≠ j₁ := by
    let : Nontrivial J[m] := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    exact exists_ne j₀ |>.imp (fun _ h ↦ Ne.symm h)
  obtain ⟨j₁, hj₁⟩ := hother
  obtain ⟨q₀, hq₀, hq₁⟩ := exists_typeA_planeIndexEquiv j₀ j₁ hj₁
  let idG := MonoidHom.id G
  have hid (v : 𝔤) : LieGroups.homLieDifferential (I := I) (J := I) idG v = v :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := I) (G := G)) v
  have hidS : Function.Surjective (LieGroups.homLieDifferential (I := I) (J := I) idG) :=
    fun v ↦ ⟨v, hid v⟩
  have hDf (v : 𝔤) : matrixGroupLieDifferential f hf v =
      (d (LieGroups.homLieDifferential (I := I) (J := I) idG v) : M[m]) := by
    rw [hid, hd]
  obtain ⟨e, e', q, hlong, β₀, hβ₀, hβproj⟩ := exists_typeB_referenceCompactCurves_with_weights
    (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) a θ hs hi ha
    φ hφ γ hγ d hθd x hx u hu q₀ idG contMDiff_id Function.injective_id hidS f hf hDf
    (fun α t ↦ C.proj (γ α t : E)) (fun _ _ ↦ rfl)
    (fun α t ↦ p (γ α t)) (fun α t ↦ hblock (D.proj (γ α t)))
  have hβ : β₀ = α₀ := by
    apply Subtype.ext
    ext v
    rw [hβ₀, hq₀, hα₀]
  subst β₀
  refine exists_typeB_coverCompact_product_from_reference_roots hm CL CR hL hR
    p hp hps D.proj D.z D.z_ne_one D.z_mul_z hz Q b hroots γ
    (fun α ↦ (hγ α).1.continuous) (fun α ↦ (hγ α).2.1)
    (fun α ↦ (hγ α).2.2.1) ?_ α₀ j₀ hα₀' hshort' e e' q ?_ ?_
  · intro α
    exact ⟨fun h ↦ Subtype.ext ((hper α).1 h), fun h ↦ Subtype.ext ((hper α).2 h)⟩
  · rcases hβproj with h | h
    · exact ⟨1, Or.inl rfl, fun t ↦ by simpa [orthogonalDoubledPlaneRotation] using h t⟩
    · exact ⟨-1, Or.inr rfl, fun t ↦ by simpa [orthogonalDoubledPlaneRotation] using h t⟩
  · intro δ hδ
    obtain ⟨α, ⟨s, hs, he⟩, hproj⟩ := hlong δ hδ
    refine ⟨α, ⟨j₀, j₁, hj₁, s, hs, ?_⟩, ?_⟩
    · apply LinearMap.ext
      intro v
      change α.1 v = _
      simpa only [hq₀, hq₁, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hb] using he v
    · rcases hproj with h | h
      · exact ⟨1, Or.inl rfl, fun t ↦ by simpa [orthogonalPairedPlaneRotation] using h t⟩
      · exact ⟨-1, Or.inr rfl, fun t ↦ by simpa [orthogonalPairedPlaneRotation] using h t⟩

end Langlands.RealCoveringGroups
