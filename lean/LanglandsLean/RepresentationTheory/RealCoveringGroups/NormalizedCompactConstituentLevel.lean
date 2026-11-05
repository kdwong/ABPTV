import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations

/-! # Level on the identity component of the covered compact group -/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B K M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (C.preimage K)] [LieGroup IK ∞ (C.preimage K)] [CompactSpace (C.preimage K)]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance constituentLevelRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance constituentLevelAmbientFinite : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

local notation "K̃" => RealCoveringGroup.AlgebraicDoubleCover.preimage C K

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The level defined by the original normalized compact root operators of
an irreducible representation is the level on each nonzero constituent
of its restriction to the compact identity component.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem hasRepresentationLevelAtMost_iff_of_normalized_compact_constituent
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    [LocallyConnectedSpace K̃] [LocallyPathConnectedSpace K]
    {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
    {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    {γ : a.root → ℝ → K̃}
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ γ)
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -(h : _))
    (hAcomm : ∀ x y : borelThetaIntersection θ B, Commute (x : G) (y : G))
    (hM : ∀ k : K, ∃ m : M, (m : G) ∈ connectedComponent (k : G))
    (hK₀ : ∀ k : K, (k : G) ∈ connectedComponent (1 : G) ↔ k ∈ connectedComponent (1 : K))
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f i))
    (hdf : ∀ i (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f i) 1 X = φ i (sl2TangentLieEquiv X))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K̃ V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ) :
    let S := Subgroup.connectedComponentOfOne K̃
    let O : TopologicalSpace.Opens K̃ := ⟨(S : Set K̃), isOpen_connectedComponent⟩
    let : ChartedSpace HK S := inferInstanceAs (ChartedSpace HK O)
    ∃ (δ : a.root → ℝ → S) (hδ₀ : ∀ i, δ i 0 = 1),
      (∀ i t, (δ i t : K̃) = γ i t) ∧ (∀ i, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (δ i)) ∧
      ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
        [Nontrivial W] (hW : Module.Finite ℂ W) (σ : Representation ℂ S W)
        (hσ : IsSmoothFiniteRepresentation (I := IK) hW σ)
        (j : σ.IntertwiningMap (ρ.comp S.subtype)), Function.Injective j → ∀ c : ℝ,
        HasRepresentationLevelAtMost hV ρ hρ (compactRootVectors hR) c ↔
          HasRepresentationLevelAtMost hW σ hσ (fun i ↦ rootCompactGenerator (δ i) (hδ₀ i)) c := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let p : K̃ →* K := C.proj.subgroupComap K
  let Q := M.subgroupOf K
  have hMK : M ≤ K := by
    rw [hR.2.1, hR.1]
    exact inf_le_right
  have hQ (k : K) : ∃ m : Q, (m : K) ∈ connectedComponent k := by
    obtain ⟨m, hm⟩ := hM k
    let x : K := ⟨m, hMK m.property⟩
    have h₁ : ((k⁻¹ * x : K) : G) ∈ connectedComponent (1 : G) := by
      change (k : G)⁻¹ * (m : G) ∈ connectedComponent (1 : G)
      have hc : Continuous (fun y : G ↦ (k : G)⁻¹ * y) := continuous_const.mul continuous_id
      simpa only [inv_mul_cancel] using hc.mapsTo_connectedComponent (k : G) hm
    have h₂ := (hK₀ (k⁻¹ * x)).mp h₁
    have hc : Continuous (fun y : K ↦ k * y) := continuous_const.mul continuous_id
    refine ⟨⟨x, m.property⟩, ?_⟩
    simpa only [mul_one, mul_inv_cancel_left] using hc.mapsTo_connectedComponent (1 : K) h₂
  have hprod := exists_identityComponent_mul_preimage_of_coveringMap
    (E := ↥K̃) p (preimage_proj_isCoveringMap C K hp) Q hQ
  have hrot (i : a.root) := (hR.2.2.2.2.2 i).2.1
  have hperiod (i : a.root) := (hrot i).four_pi_of_integrates C hp K hi (f i) (hf i) (hdf i)
  have hconj (m : Q.comap p) (i : a.root) :
      (∀ t, m.1 * γ i t * m.1⁻¹ = γ i t) ∨
      (∀ t, m.1 * γ i t * m.1⁻¹ = γ i (-t)) := by
    let x : C.preimage M := ⟨(m.1 : E), m.property⟩
    rcases normalizedRootRotation_conj_eq_or_reverse hR hp hi ha hAcomm x i with h | h
    · exact Or.inl fun t ↦ Subtype.ext (h t)
    · exact Or.inr fun t ↦ Subtype.ext (h t)
  obtain ⟨δ, hδ₀, hδ, hδs, hlevel⟩ :=
    hasRepresentationLevelAtMost_iff_of_signed_component_rotations (K := ↥K̃) (Q.comap p) hprod hV ρ hρ γ
      (fun i ↦ (hrot i).1) (fun i ↦ (hrot i).2.1) (fun i ↦ (hrot i).2.2.1) hperiod hconj
  refine ⟨δ, hδ₀, hδ, hδs, ?_⟩
  intro W _ _ _ _ _ hW σ hσ j hj c
  change HasRepresentationLevelAtMost hV ρ hρ
    (fun i ↦ rootCompactGenerator (I := IK) (γ i) (hrot i).2.1) c ↔ _
  exact hlevel hW σ hσ j hj c

end Langlands.RealCoveringGroups
