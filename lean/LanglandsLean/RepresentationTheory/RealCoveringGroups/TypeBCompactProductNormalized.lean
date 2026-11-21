import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankTwoRightCoverLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankTwoSpinCircle
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalFactorCoverLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRootTurnCompactComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteRotationKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups

/-! The compact product comparison for the normalized matrix
rotations of type B in every rank at least two. -/

noncomputable section

open Matrix RealCoveringGroup Topology
namespace Langlands.RealCoveringGroups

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

end Langlands.RealCoveringGroups
