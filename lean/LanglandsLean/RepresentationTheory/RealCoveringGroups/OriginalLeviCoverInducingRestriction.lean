import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviInducingKernelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorInducingData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover

/-! # Normalized inducing data on the original covering Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology
open Langlands.AlgebraicGeometry Langlands.Tori RealCoveringGroup
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] intersectionOver intersectionGrpObj intersectionTopology
  intersectionSmooth intersectionCharts intersectionLieGroup intersectionTopologicalGroup
  originalLeviBorelT2 algebraicCentralizerMinSmoothness

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The original covering Levi has smooth inducing and compact factors.
The finite retraction and logarithm use the actual projections of the
covering Borel, and the finite retraction kernel is simply connected
and locally path connected.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_originalCoveringLevi_inducing_data_of_ambient_factorization
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (B P : Subobject G) (hB : IsClosedSubgroupScheme G B) (hBP : B ≤ P)
    [IsAffine (B : Grp (Over S)).X.left] [Smooth (B : Grp (Over S)).X.hom]
    {T : Grp (Over S)} [IsAffine T.X.left] [Smooth T.X.hom]
    (hT : IsSplitTorus ℝ T) (j : T ⟶ (B : Grp (Over S))) (H : Tangent T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) :
    let s := realGroupHom (j ≫ B.arrow) (lieGroupExp (I := Chart T) H)
    let L := subgroupSchemePoints G (algebraicRealPointCentralizer G s) pt
    let P₀ := subgroupSchemePoints G P pt
    let B₀ := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    s ≫ ϑ.hom.hom = s⁻¹ →
    borelThetaIntersection θ P₀ = L →
    ∀ {EB EK A : Type*}
      [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
      [NormedAddCommGroup EK] [NormedSpace ℝ EK]
      [NormedAddCommGroup A] [NormedSpace ℝ A]
      [ChartedSpace EB B₀] [LieGroup 𝓘(ℝ, EB) ∞ B₀]
      [ChartedSpace EK K] [CompactSpace K] [Finite ↥(B₀ ⊓ K)],
      ContMDiff 𝓘(ℝ, EB) (Chart G) ∞ B₀.subtype →
      ContMDiff 𝓘(ℝ, EK) (Chart G) ∞ K.subtype →
    ∀ (m : B₀ →* ↥(B₀ ⊓ K)) [ContractibleSpace m.ker], Continuous m →
      (∀ z : ↥(B₀ ⊓ K), m (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (logA : B₀ →* Multiplicative A),
      ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x : B₀ ↦ (logA x).toAdd) →
      (∀ z : ↥(B₀ ⊓ K), logA (Subgroup.inclusion inf_le_left z) = 1) →
    ∀ (b : (pt ⟶ G.X) → B₀) (k : (pt ⟶ G.X) → K),
      ContMDiff (Chart G) 𝓘(ℝ, EB) ∞ b →
      ContMDiff (Chart G) 𝓘(ℝ, EK) ∞ k →
      (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1) →
    ∀ (hLP : L ≤ P₀) (r : P₀ →* L) [ConnectedSpace r.ker], Continuous r →
      (∀ l : L, r (Subgroup.inclusion hLP l) = l) →
      (∀ x : r.ker, ((x : P₀) : pt ⟶ G.X) ∈ B₀) →
    ∀ {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (Z : AlgebraicDoubleCover (pt ⟶ G.X) E) (hZ : IsCoveringMap (Z.proj : E → (pt ⟶ G.X))),
    let D := B₀.comap L.subtype
    let F := K.comap L.subtype
    let p := Z.proj.subgroupComap L
    let hp := preimage_proj_isCoveringMap Z L hZ
    let DT := D.comap p
    let FT := F.comap p
    let hDT := (hp.restrictPreimage (D : Set L)).isLocalHomeomorph
    let hFT := (hp.restrictPreimage (F : Set L)).isLocalHomeomorph
    let pD := p.subgroupComap D
    let pM : ↥(DT ⊓ FT) →* ↥(D ⊓ F) := p.subgroupComap (D ⊓ F)
    let qD := L.subtype.subgroupComap B₀
    let qM : ↥(D ⊓ F) →* ↥(B₀ ⊓ K) := L.subtype.subgroupComap (B₀ ⊓ K)
    ∃ (nL : ℕ) (cL : ChartedSpace (Fin nL → ℝ) L), let := cL
    ∃ (nD : ℕ) (cD : ChartedSpace (Fin nD → ℝ) D), let := cD
    ∃ (nF : ℕ) (cF : ChartedSpace (Fin nF → ℝ) F), let := cF
      let : ChartedSpace (Fin nL → ℝ) (Z.preimage L) := coverPreimageChartedSpace Z L hZ
      let : ChartedSpace (Fin nD → ℝ) DT := localHomeomorphPullbackChartedSpace hDT
      let : ChartedSpace (Fin nF → ℝ) FT := localHomeomorphPullbackChartedSpace hFT
      LieGroup 𝓘(ℝ, Fin nL → ℝ) ∞ L ∧ LieGroup 𝓘(ℝ, Fin nL → ℝ) ∞ (Z.preimage L) ∧
      LieGroup 𝓘(ℝ, Fin nD → ℝ) ∞ DT ∧ LieGroup 𝓘(ℝ, Fin nF → ℝ) ∞ FT ∧
      CompactSpace FT ∧ DiscreteTopology ↥(DT ⊓ FT) ∧
      ∃ (mT : DT →* ↥(DT ⊓ FT)) (bT : Z.preimage L → DT) (kT : Z.preimage L → FT),
        Continuous mT ∧ (qM.comp pM).comp mT = m.comp (qD.comp pD) ∧
        (∀ z : ↥(DT ⊓ FT), mT (Subgroup.inclusion inf_le_left z) = z) ∧
        SimplyConnectedSpace mT.ker ∧ LocallyPathConnectedSpace mT.ker ∧
        ContMDiff 𝓘(ℝ, Fin nD → ℝ) 𝓘(ℝ, A) ∞ (fun x : DT ↦ (logA (qD (pD x))).toAdd) ∧
        (∀ z : ↥(DT ⊓ FT), logA (qD (pD (Subgroup.inclusion inf_le_left z))) = 1) ∧
        ContMDiff 𝓘(ℝ, Fin nL → ℝ) 𝓘(ℝ, Fin nD → ℝ) ∞ bT ∧
        ContMDiff 𝓘(ℝ, Fin nL → ℝ) 𝓘(ℝ, Fin nF → ℝ) ∞ kT ∧
        ∀ x, (bT x).val * (kT x).val = x := by
  intro s L P₀ B₀ K hs hOpp EB EK A _ _ _ _ _ _ _ _ _ _ _ _ hBi hKi
    m _ hm hret logA hlog hlogM b k hb hk hBK hLP r _ hr hrr hrB E _ _ _ Z hZ
    D F p hp DT FT hDT hFT pD pM qD qM
  obtain ⟨nL, cL, nD, cD, nF, cF, hLL, hDL, hFL, hcompact, hfinite,
    mL, bL, kL, hmL, hmLproj, hretL, hlogL, hlogML, hbL, hkL, hBKL, _, _, hTopology⟩ :=
    exists_originalLevi_inducing_data_of_ambient_factorization G B P hB hBP hT j H ϑ hϑ θ hθ
      hs hOpp hBi hKi m hm hret logA hlog hlogM b k hb hk hBK
  let := cL
  let := cD
  let := cF
  let := hLL
  let := hDL
  let := hFL
  let := hcompact
  let := hfinite
  let hdiscreteL : DiscreteTopology ↥(D ⊓ F) := Finite.instDiscreteTopology
  let := hdiscreteL
  obtain ⟨hsL, hlL⟩ := hTopology hLP r hr hrr hrB
  let := hsL
  let := hlL
  let : Group L := Subgroup.toGroup L
  let : Group (Z.preimage L) := Subgroup.toGroup (Z.preimage L)
  have hfiniteProj := @proj_ker_finite L (Z.preimage L) (Subgroup.toGroup L)
    (Subgroup.toGroup (Z.preimage L)) (preimageCover Z L)
  let := hfiniteProj
  let : ChartedSpace (Fin nL → ℝ) (Z.preimage L) := coverPreimageChartedSpace Z L hZ
  let : ChartedSpace (Fin nD → ℝ) DT := localHomeomorphPullbackChartedSpace hDT
  let : ChartedSpace (Fin nF → ℝ) FT := localHomeomorphPullbackChartedSpace hFT
  obtain ⟨hLT, hBT, hKT, hcompactT, hdiscrete, mT, bT, kT, hmT, hretT, hmTproj,
    hsT, hlT, hbT, hkT, hBKT⟩ :=
    @exists_leviFactor_inducing_data_of_covering L (Z.preimage L)
      (Fin nL → ℝ) (Fin nD → ℝ) (Fin nF → ℝ)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (Subgroup.toGroup L) inferInstance inferInstance cL hLL
      (Subgroup.toGroup (Z.preimage L)) inferInstance inferInstance
      p hp (preimage_proj_surjective Z L) hfiniteProj
      D F cD cF hDL hFL hcompact hdiscreteL mL hmL hretL hsL hlL bL kL hbL hkL hBKL
  have hproj : (qM.comp pM).comp mT = m.comp (qD.comp pD) := by
    apply MonoidHom.ext
    intro x
    exact (congrArg qM (DFunLike.congr_fun hmTproj x)).trans
      (DFunLike.congr_fun hmLproj (pD x))
  have hlocalD : IsLocalDiffeomorph 𝓘(ℝ, Fin nD → ℝ) 𝓘(ℝ, Fin nD → ℝ) ∞
      (pD : DT → D) :=
    localHomeomorphPullback_isLocalDiffeomorph (U := DT) (B := D) (f := pD) hDT
  have hpD := hlocalD.contMDiff
  exact ⟨nL, cL, nD, cD, nF, cF, hLL, hLT, hBT, hKT, hcompactT, hdiscrete,
    mT, bT, kT, hmT, hproj, hretT, hsT, hlT, hlogL.comp hpD,
    fun z ↦ hlogML (pM z), hbT, hkT, hBKT⟩

end Langlands.RealCoveringGroups
