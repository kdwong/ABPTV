import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviInducingRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviBorelLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviInducingKernelRestriction

/-! # Restricted inducing data on the real algebraic Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.Tori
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

/-- The inducing data on the real centralizer of `s`, together with the
normalization and smoothness inherited from the ambient inducing data. -/
abbrev OriginalLeviInducingData
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (B P : Subobject G) (θ : MulAut (pt ⟶ G.X)) (s : pt ⟶ G.X)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (m : subgroupSchemePoints G B pt →*
      ↥(subgroupSchemePoints G B pt ⊓ cartanFixedSubgroup θ))
    (logA : subgroupSchemePoints G B pt →* Multiplicative A) : Prop :=
    let L := subgroupSchemePoints G (algebraicRealPointCentralizer G s) pt
    let P₀ := subgroupSchemePoints G P pt
    let B₀ := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let D := B₀.comap L.subtype
    let F := K.comap L.subtype
    let qD := L.subtype.subgroupComap B₀
    let qM : ↥(D ⊓ F) →* ↥(B₀ ⊓ K) := L.subtype.subgroupComap (B₀ ⊓ K)
    ∃ (nL : ℕ) (cL : ChartedSpace (Fin nL → ℝ) L), let := cL
    ∃ (nD : ℕ) (cD : ChartedSpace (Fin nD → ℝ) D), let := cD
    ∃ (nF : ℕ) (cF : ChartedSpace (Fin nF → ℝ) F), let := cF
      LieGroup 𝓘(ℝ, Fin nL → ℝ) ∞ L ∧ LieGroup 𝓘(ℝ, Fin nD → ℝ) ∞ D ∧
      LieGroup 𝓘(ℝ, Fin nF → ℝ) ∞ F ∧ CompactSpace F ∧ Finite ↥(D ⊓ F) ∧
      ∃ (mL : D →* ↥(D ⊓ F)) (bL : L → D) (kL : L → F),
        Continuous mL ∧ qM.comp mL = m.comp qD ∧
        (∀ z : ↥(D ⊓ F), mL (Subgroup.inclusion inf_le_left z) = z) ∧
        ContMDiff 𝓘(ℝ, Fin nD → ℝ) 𝓘(ℝ, A) ∞ (fun x : D ↦ (logA (qD x)).toAdd) ∧
        (∀ z : ↥(D ⊓ F), logA (qD (Subgroup.inclusion inf_le_left z)) = 1) ∧
        ContMDiff 𝓘(ℝ, Fin nL → ℝ) 𝓘(ℝ, Fin nD → ℝ) ∞ bL ∧
        ContMDiff 𝓘(ℝ, Fin nL → ℝ) 𝓘(ℝ, Fin nF → ℝ) ∞ kL ∧
        (∀ l, (bL l : L) * (kL l : L) = l ∧ mL (bL l) = 1) ∧
        ContMDiff 𝓘(ℝ, Fin nL → ℝ) (Chart G) ∞ L.subtype ∧
        (∃ cI : ChartedSpace (Fin nD → ℝ) ↥(B₀ ⊓ L), let := cI
          LieGroup 𝓘(ℝ, Fin nD → ℝ) ∞ ↥(B₀ ⊓ L) ∧
            ContMDiff 𝓘(ℝ, Fin nD → ℝ) (Chart G) ∞ (B₀ ⊓ L).subtype) ∧
        ∀ (hLP : L ≤ P₀) (r : P₀ →* L) [ConnectedSpace r.ker] [ContractibleSpace m.ker],
          Continuous r → (∀ l : L, r (Subgroup.inclusion hLP l) = l) →
          (∀ x : r.ker, ((x : P₀) : pt ⟶ G.X) ∈ B₀) →
          SimplyConnectedSpace mL.ker ∧ LocallyPathConnectedSpace mL.ker

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The normalized Borel and compact data restrict to the actual real
points of the algebraic exponential centralizer. The inherited smooth
structures and smooth factors use the original inclusions.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_originalLevi_inducing_data_of_ambient_factorization
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (B P : Subobject G) (hB : IsClosedSubgroupScheme G B) (hBP : B ≤ P)
    [IsAffine (B : Grp (Over S)).X.left] [Smooth (B : Grp (Over S)).X.hom]
    {T : Grp (Over S)} [IsAffine T.X.left] [Smooth T.X.hom]
    (hT : IsSplitTorus ℝ T) (j : T ⟶ (B : Grp (Over S))) (H : Tangent T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) :
    let s := realGroupHom (j ≫ B.arrow) (lieGroupExp (I := Chart T) H)
    let C := algebraicRealPointCentralizer G s
    let L := subgroupSchemePoints G C pt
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
    ∀ (m : B₀ →* ↥(B₀ ⊓ K)), Continuous m →
      (∀ z : ↥(B₀ ⊓ K), m (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (logA : B₀ →* Multiplicative A),
      ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x : B₀ ↦ (logA x).toAdd) →
      (∀ z : ↥(B₀ ⊓ K), logA (Subgroup.inclusion inf_le_left z) = 1) →
    ∀ (b : (pt ⟶ G.X) → B₀) (k : (pt ⟶ G.X) → K),
      ContMDiff (Chart G) 𝓘(ℝ, EB) ∞ b →
      ContMDiff (Chart G) 𝓘(ℝ, EK) ∞ k →
      (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1) →
    OriginalLeviInducingData G B P θ s m logA := by
  intro s C L P₀ B₀ K hs hOpp EB EK A _ _ _ _ _ _ _ _ _ _ _ _ hBi hKi
    m hm hret logA hlog hlogM b k hb hk hBK
  unfold OriginalLeviInducingData
  intro L' P' B' K' D F qD qM
  let f := j ≫ B.arrow
  let df := LieGroups.homLieDifferential (I := Chart T) (J := Chart G) (realGroupHom f)
  have hs' : s = lieGroupExp (I := Chart G) (df H) :=
    lieGroupExp_naturality (realGroupHom f) (realGroupHom_smooth f) H
  have hRange : df H ∈ df.toLinearMap.range := ⟨H, rfl⟩
  have hS : Smooth (C : Grp (Over S)).X.hom := by
    change Smooth (algebraicRealPointCentralizer G s : Grp (Over S)).X.hom
    rw [hs']
    exact algebraicRealPointCentralizer_exp_smooth_of_splitTorus f hT (df H) hRange
  have hC := isClosedSubgroupScheme_algebraicRealPointCentralizer G s
  have hLc : IsClosed (L : Set (pt ⟶ G.X)) := isClosed_subgroupSchemeRealPoints G C hC
  have hLP : L ≤ P₀ := by
    rw [← hOpp, borelThetaIntersection]
    exact inf_le_left
  have hPK : P₀ ⊓ K ≤ L := by
    rw [← hOpp, ← compactCartanIntersection_eq]
    exact inf_le_left
  have hKC : K ⊓ L = P₀ ⊓ K :=
    le_antisymm (le_inf (inf_le_right.trans hLP) inf_le_left) (le_inf inf_le_right hPK)
  obtain ⟨nL, cL, hLL, hLi, _⟩ := exists_lieGroup_subgroupSchemeRealPoints G C hC hS
  let := cL
  let := hLL
  have hd := exists_lieGroup_originalBorel_centralizer_intersection
    G B hB j hT H (realGroupHom_smooth j)
  dsimp only at hd
  rw [← subgroupSchemePoints_algebraicRealPointCentralizer G s] at hd
  obtain ⟨nD, cD₀, hDL, hDi, hDinj⟩ := hd
  let := cD₀
  let := hDL
  have hf := exists_lieGroup_parabolic_compact_intersection G P₀ s ϑ hϑ hs θ hθ hOpp hS
  rw [← hKC] at hf
  obtain ⟨nF, cF₀, hFL, hFi, hFinj⟩ := hf
  let := cF₀
  let := hFL
  obtain ⟨cD, cF, hLieD, hLieF, hcompact, hfinite, mL, bL, kL, hmL, hmcomp, hretL,
    hlogL, hlogML, hbL, hkL, hfactor⟩ :=
    exists_levi_inducing_data_of_ambient_factorization B₀ P₀ L K
      (subgroupSchemePoints_mono G hBP pt) hLP hPK hLc hLi hBi hKi hDi hDinj
      hFi hFinj m hm hret logA hlog hlogM b k hb hk hBK
  refine ⟨nL, cL, nD, cD, nF, cF, hLL, hLieD, hLieF, hcompact, hfinite,
    mL, bL, kL, hmL, hmcomp, hretL, hlogL, hlogML, hbL, hkL, fun l ↦ (hfactor l).2.2,
    hLi, ⟨cD₀, hDL, hDi⟩, ?_⟩
  intro hLP' r _ _ hr hrret hrB
  let := cD
  let : DiscreteTopology ↥(B₀ ⊓ K) := Finite.instDiscreteTopology
  let : DiscreteTopology ↥(D ⊓ F) := Finite.instDiscreteTopology
  let : LocallyPathConnectedSpace D := ChartedSpace.locallyPathConnectedSpace (Fin nD → ℝ) D
  obtain ⟨_, _, _, _, _, _, hsL, hlL⟩ := exists_levi_inducingKernel_topology_of_parabolic_retraction
    B₀ P₀ L K (subgroupSchemePoints_mono G hBP pt) hLP' r hr hrret hrB m hm mL hmL hmcomp
  exact ⟨hsL, hlL⟩

end Langlands.RealCoveringGroups
