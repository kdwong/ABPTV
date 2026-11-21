import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactPetiteSimpleIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover

/-!
# The metaplectic alternatives in Proposition 13.18

The home entry is `unitary_shimura.petite_simple_intertwiner`.
Metaplecticity is the existing smooth nonfactorization condition on the
original rank-one lift. Its kernel criterion derives the two-pi action;
neither that action nor a scalar formula is an additional hypothesis.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold Classical

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Proposition 13.18 for the original double cover and rank-one lift.
The coefficient is two precisely for a metaplectic root. The period and
minimal-weight alternative are derived from the original covering homomorphism.

Blueprint: unitary_shimura.petite_simple_intertwiner
-/
theorem original_petite_simple_intertwiner
    {G G₀ E H EK HK V W : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IE : ModelWithCorners ℝ E H} [ChartedSpace H G]
    [Group G₀] (C : RealCoveringGroup.AlgebraicDoubleCover G₀ G)
    (A : Subgroup G) (K₀ : Subgroup G₀)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (C.preimage K₀)]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    (μ : Representation ℂ (C.preimage K₀) V)
    (μ₀ : Representation ℂ (C.preimage K₀) W)
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := IK) hW μ₀)
    (hgen : (preimageCover C K₀).IsGenuine μ₀)
    (F : (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* G)
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ F)
    (f : RealCoveringGroup.RealSL 2 →* G₀)
    (hd : C.proj.comp F = f.comp sl2DoubleCover.proj)
    (r : ℝ → C.preimage K₀) (hr : ContMDiff 𝓘(ℝ, ℝ) IK ∞ r)
    (h0 : r 0 = 1) (hadd : ∀ s t, r (s + t) = r s * r t)
    (hlift : ∀ t : ℝ, (r t : G) =
      F (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t))
    (hπ : (r Real.pi : G) ∈ A)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := IK) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := IK) r h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (n : ↥(C.preimage K₀ ⊓ Subgroup.normalizer A))
    (hn : Subgroup.inclusion
      (inf_le_left : C.preimage K₀ ⊓ Subgroup.normalizer A ≤ C.preimage K₀) n =
        r (Real.pi / 2)) :
    let metaplectic := IsMetaplecticRankOneMap
      (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover F
    let κ : ℝ := if metaplectic then 1 / 2 else 0
    let τ : ℂ := if metaplectic then 2 else 1
    let i := Subgroup.inclusion (inf_le_right : A ⊓ C.preimage K₀ ≤ C.preimage K₀)
    let M := CompactMultiplicity A (C.preimage K₀) (μ₀.comp i) μ
    let Q := compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl
      (QuotientGroup.mk n)
    ∀ S : ℂ → Module.End ℂ M,
      (∀ φ v, MeromorphicOn (fun z ↦ (S z φ) v) univ) →
      (∀ (s : ℝ), 0 < s → ∀ φ v, (S (s : ℂ) φ) v =
        rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap v) →
      (∀ (φ : M) (v : V) (z : ℂ),
        (fun w ↦ (S w φ) v) =ᶠ[𝓝[≠] z]
          (fun w ↦ (normalizedWeylFactor Q (τ * w) φ) v)) ∧
      (∀ z : ℂ, 1 + τ * z ≠ 0 →
        (∀ φ v, ContinuousAt (fun w ↦ (S w φ) v) z) →
        S z = normalizedWeylFactor Q (τ * z)) := by
  intro metaplectic κ τ i M Q S hmer hreal
  have h4 : r (4 * Real.pi) = 1 := by
    apply Subtype.ext
    rw [hlift, sl2RotationLift_four_pi, map_one]
    rfl
  have hTwo : (κ = 0 ∧ r (2 * Real.pi) = 1) ∨
      (κ = 1 / 2 ∧ ∀ w : W, μ₀ (r (2 * Real.pi)) w = -w) := by
    by_cases hm : metaplectic
    · right
      refine ⟨by simp [κ, hm], ?_⟩
      have hkernel := (isMetaplecticRankOneMap_iff_eq_kernel sl2DoubleCover
        sl2DoubleCover_isLocalDiffeomorph C F hF f hd).mp hm
      have htwo : r (2 * Real.pi) = (preimageCover C K₀).z := by
        apply Subtype.ext
        rw [hlift, sl2RotationLift_two_pi_eq_z, hkernel, preimageCover_z]
      intro w
      rw [htwo]
      exact hgen w
    · left
      refine ⟨by simp [κ, hm], ?_⟩
      have hkernel : F sl2DoubleCover.z = 1 := by
        by_contra hne
        exact hm ((isMetaplecticRankOneMap_iff_ne_one sl2DoubleCover
          sl2DoubleCover_isLocalDiffeomorph F hF).mpr hne)
      apply Subtype.ext
      rw [hlift, sl2RotationLift_two_pi_eq_z, hkernel]
      rfl
  have hscale (z : ℂ) : z / ((1 - κ : ℝ) : ℂ) = τ * z := by
    by_cases hm : metaplectic <;> simp [κ, τ, hm] <;> ring
  have hh := compact_petite_simple_intertwiner A (C.preimage K₀) μ μ₀
    hV hμ hW hμ₀ r hr h0 hadd h4 hπ hlevel hlevel₀ κ hTwo n hn S hmer hreal
  simpa only [hscale] using hh

end Langlands.RealCoveringGroups
