import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicFiltrationGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentFactorization
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Contractible

/-! # Restricted inducing data on the real algebraic Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Topology
open Langlands.AlgebraicGeometry Langlands.Tori LieAlgebra LieAlgebra.IsKilling LieModule
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] RealGroupPoints.over RealGroupPoints.groupObject RealGroupPoints.topology
  RealGroupPoints.smooth RealGroupPoints.charts RealGroupPoints.lieGroup
  RealGroupPoints.topologicalGroup RealGroupPoints.hausdorff algebraicCentralizerMinSmoothness kernelFiniteDimensional

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

/-- The inducing data on the real centralizer of `s`, together with the
normalization and smoothness inherited from the ambient inducing data. -/
abbrev OriginalLeviInducingData
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (B : Subobject G) (θ : MulAut (pt ⟶ G.X)) (s : pt ⟶ G.X)
    {EB A : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [ChartedSpace EB (subgroupSchemePoints G B pt)] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (logA : subgroupSchemePoints G B pt →* Multiplicative A) : Prop :=
    let L := subgroupSchemePoints G (algebraicRealPointCentralizer G s) pt
    let B₀ := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let D := B₀.comap L.subtype
    let F := K.comap L.subtype
    let qD := L.subtype.subgroupComap B₀
    ∃ (nL : ℕ) (cL : ChartedSpace (Fin nL → ℝ) L), let := cL
    ∃ (nD : ℕ) (cD : ChartedSpace (Fin nD → ℝ) D), let := cD
    ∃ (nF : ℕ) (cF : ChartedSpace (Fin nF → ℝ) F), let := cF
      LieGroup 𝓘(ℝ, Fin nL → ℝ) ∞ L ∧ LieGroup 𝓘(ℝ, Fin nD → ℝ) ∞ D ∧
      LieGroup 𝓘(ℝ, Fin nF → ℝ) ∞ F ∧ CompactSpace F ∧ Finite ↥(D ⊓ F) ∧
      ∃ (mL : D →* ↥(D ⊓ F)) (bL : L → D) (kL : L → F),
        Continuous mL ∧ (∀ z : ↥(D ⊓ F), mL (Subgroup.inclusion inf_le_left z) = z) ∧
        ContMDiff 𝓘(ℝ, Fin nD → ℝ) 𝓘(ℝ, EB) ∞ qD ∧
        (∀ z : ↥(D ⊓ F), logA (qD (Subgroup.inclusion inf_le_left z)) = 1) ∧
        ContMDiff 𝓘(ℝ, Fin nL → ℝ) 𝓘(ℝ, Fin nD → ℝ) ∞ bL ∧
        ContMDiff 𝓘(ℝ, Fin nL → ℝ) 𝓘(ℝ, Fin nF → ℝ) ∞ kL ∧
        (∀ l, (bL l : L) * (kL l : L) = l ∧ mL (bL l) = 1) ∧
        ContMDiff 𝓘(ℝ, Fin nL → ℝ) (Chart G) ∞ L.subtype ∧
        (∃ cI : ChartedSpace (Fin nD → ℝ) ↥(B₀ ⊓ L), let := cI
          LieGroup 𝓘(ℝ, Fin nD → ℝ) ∞ ↥(B₀ ⊓ L) ∧
            ContMDiff 𝓘(ℝ, Fin nD → ℝ) (Chart G) ∞ (B₀ ⊓ L).subtype) ∧
        SimplyConnectedSpace mL.ker ∧ LocallyPathConnectedSpace mL.ker

private theorem contractible_ker_of_retraction
    {A B M N : Type*} [Group A] [Group B] [Group M] [Group N]
    [TopologicalSpace A] [TopologicalSpace B]
    (q : A →* B) (r : B →* A) (m : B →* M) (k : A →* N) [ContractibleSpace m.ker]
    (hq : Continuous q) (hr : Continuous r) (hret : Function.LeftInverse r q)
    (hker : ∀ a, k a = 1 ↔ m (q a) = 1) (hpres : ∀ b, m (q (r b)) = m b) :
    ContractibleSpace k.ker := by
  let i : ContinuousMap k.ker m.ker :=
    ⟨fun x ↦ ⟨q x, (hker x).mp x.property⟩, (hq.comp continuous_subtype_val).subtype_mk _⟩
  let p : ContinuousMap m.ker k.ker :=
    ⟨fun x ↦ ⟨r x, (hker _).mpr ((hpres x).trans x.property)⟩,
      (hr.comp continuous_subtype_val).subtype_mk _⟩
  have h : p.comp i = ContinuousMap.id _ := ContinuousMap.ext fun x ↦ Subtype.ext (hret x)
  exact (contractible_iff_id_nullhomotopic _).mpr
    (h ▸ ((id_nullhomotopic m.ker).comp_left i).comp_right p)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
private theorem borel_exponential_of_torus_tangent
    {T B G : Grp (Over S)}
    [IsAffine T.X.left] [Smooth T.X.hom] [IsAffine B.X.left] [Smooth B.X.hom]
    [IsAffine G.X.left] [Smooth G.X.hom]
    (j : T ⟶ B) (k : B ⟶ G) (f : T ⟶ G) (hf : j ≫ k = f)
    (hSplit : IsSplitTorus ℝ T) (X : Tangent G)
    (hX : X ∈ (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
      (realGroupHom f)).toLinearMap.range) :
    ∃ b : pt ⟶ B.X, realGroupHom k b = lieGroupExp (I := Chart G) X ∧
      Smooth (algebraicRealPointCentralizer B b : Grp (Over S)).X.hom := by
  obtain ⟨Y, hY⟩ := hX
  let t := lieGroupExp (I := Chart T) Y
  have hExpG : realGroupHom f t = lieGroupExp (I := Chart G) X := calc
    _ = lieGroupExp (I := Chart G) (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
        (realGroupHom f) Y) := lieGroupExp_naturality _ (realGroupHom_smooth f) _
    _ = _ := congrArg (fun V : Tangent G ↦ lieGroupExp (I := Chart G) V) hY
  refine ⟨realGroupHom j t, ?_, ?_⟩
  · calc
      (t ≫ j.hom.hom) ≫ k.hom.hom = t ≫ f.hom.hom := by
        rw [Category.assoc, ← Grp.comp_hom_hom, hf]
      _ = _ := hExpG
  · have hExpB : realGroupHom j t = lieGroupExp (I := Chart B)
        (LieGroups.homLieDifferential (I := Chart T) (J := Chart B) (realGroupHom j) Y) :=
      lieGroupExp_naturality _ (realGroupHom_smooth j) _
    rw [hExpB]
    exact algebraicRealPointCentralizer_exp_smooth_of_splitTorus j hSplit _
      (LinearMap.mem_range_self _ Y)

private theorem lieGroup_pullback_of_continuousMulEquiv
    {U B V : Type*} [Group U] [Group B] [TopologicalSpace U] [TopologicalSpace B]
    [IsTopologicalGroup U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V B] [LieGroup 𝓘(ℝ, V) ∞ B] (e : U ≃ₜ* B) :
    ∃ c : ChartedSpace V U, letI := c
      LieGroup 𝓘(ℝ, V) ∞ U ∧ ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e.symm := by
  let h := e.toHomeomorph.isLocalHomeomorph
  let c := localHomeomorphPullbackChartedSpace (V := V) h
  refine ⟨c, localHomeomorphPullback_lieGroup e.toMulEquiv.toMonoidHom h, ?_⟩
  intro x
  have he : (e : U → B) ∘ (e.symm : B → U) = id := funext e.apply_symm_apply
  exact (contMDiffAt_into_pullback (V := V) h).mpr
    ⟨e.symm.continuous.continuousAt, he.symm ▸ contMDiffAt_id⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The normalized Borel and compact data restrict to the actual real
points of the algebraic exponential centralizer. The inherited smooth
structures and smooth factors use the original inclusions.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_originalLevi_inducing_data_at_exponential
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [IsKilling ℝ (Tangent G)]
    (B T : Subobject G) (hB : IsClosedSubgroupScheme G B) (hT : IsClosedSubgroupScheme G T)
    [IsAffine (B : Grp (Over S)).X.left] [Smooth (B : Grp (Over S)).X.hom]
    [GeometricallyConnected (B : Grp (Over S)).X.hom]
    [IsAffine (T : Grp (Over S)).X.left] [Smooth (T : Grp (Over S)).X.hom]
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (j : (T : Grp (Over S)) ⟶ (B : Grp (Over S))) (hj : j ≫ B.arrow = T.arrow)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hθsmooth : ContMDiff (Chart G) (Chart G) ∞ θ)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (Δ : (rootSystem a).Base) (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (coroot α.val)).im)
    (Y₀ : a) (hY₀ : ∀ α : Δ.support, 0 < α.val.val Y₀)
    (ha : (LieGroups.homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
      (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule) :
    let H := imaginaryParameterElement a ν
    let s := lieGroupExp (I := Chart G) (H : Tangent G)
    let C := algebraicRealPointCentralizer G s
    let L := subgroupSchemePoints G C pt
    let B₀ := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    borelThetaIntersection θ B₀ = subgroupSchemePoints G T pt →
    LieGroups.homLieDifferential (I := Chart G) (J := Chart G) θ.toMonoidHom (H : Tangent G) = -H →
    ∀ {EB EK A : Type*}
      [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
      [NormedAddCommGroup EK] [NormedSpace ℝ EK]
      [NormedAddCommGroup A] [NormedSpace ℝ A]
      [ChartedSpace EB B₀] [LieGroup 𝓘(ℝ, EB) ∞ B₀]
      [ChartedSpace EK K] [CompactSpace K] [Finite ↥(B₀ ⊓ K)],
      ∀ (hBi : ContMDiff 𝓘(ℝ, EB) (Chart G) ∞ B₀.subtype),
      ContMDiff 𝓘(ℝ, EK) (Chart G) ∞ K.subtype →
      (LieGroups.homLieHom B₀.subtype hBi).toLinearMap.range =
        a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.val Y₀}, (rootSpace a α.val.val).toSubmodule →
    ∀ (m : B₀ →* ↥(B₀ ⊓ K)) [ContractibleSpace m.ker], Continuous m →
      (∀ z : ↥(B₀ ⊓ K), m (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (logA : B₀ →* Multiplicative A),
      (∀ z : ↥(B₀ ⊓ K), logA (Subgroup.inclusion inf_le_left z) = 1) →
    ∀ (b : (pt ⟶ G.X) → B₀) (k : (pt ⟶ G.X) → K),
      ContMDiff (Chart G) 𝓘(ℝ, EB) ∞ b →
      ContMDiff (Chart G) 𝓘(ℝ, EK) ∞ k →
      (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1) →
    Smooth (C : Grp (Over S)).X.hom ∧ OriginalLeviInducingData G B θ s (EB := EB) logA := by
  intro H s C L B₀ K hCartan hneg EB EK A _ _ _ _ _ _ _ _ _ _ _ _ hBi hKi hBr
    m _ hm hret logA hlogM b k hb hk hBK
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  have hBr_alg := (originalRealSubgroup_realDifferential_range G B hB hBi).trans hBr
  obtain ⟨hS, P, hBP, hOpp, R, hR, hRret, hRM⟩ :=
    exists_originalStandardParabolic_levi_retraction G B T hB hT hSplit ϑ hϑ θ hθ
      hCartan a ν Δ hdom Y₀ hY₀ ha hBr_alg
  let P₀ := subgroupSchemePoints G P pt
  have hH : (H : Tangent G) ∈ (LieGroups.homLieDifferential (I := Chart (T : Grp (Over S)))
      (J := Chart G) (realGroupHom T.arrow)).toLinearMap.range := by
    rw [ha]
    exact H.property
  obtain ⟨bY, hYI, hSb⟩ := borel_exponential_of_torus_tangent
    j B.arrow T.arrow hj hSplit (H : Tangent G) hH
  have hs : s ≫ ϑ.hom.hom = s⁻¹ := calc
    _ = θ s := (hθ s).symm
    _ = lieGroupExp (I := Chart G) (LieGroups.homLieDifferential
        (I := Chart G) (J := Chart G) θ.toMonoidHom (H : Tangent G)) :=
      lieGroupExp_naturality (I := Chart G) (J := Chart G) θ.toMonoidHom hθsmooth (H : Tangent G)
    _ = lieGroupExp (I := Chart G) (-(H : Tangent G)) :=
      congrArg (fun X : Tangent G ↦ lieGroupExp (I := Chart G) X) hneg
    _ = s⁻¹ := lieGroupExp_neg (I := Chart G) (H : Tangent G)
  refine ⟨hS, ?_⟩
  unfold OriginalLeviInducingData
  intro L' B' K' D F qD
  let qM : ↥(D ⊓ F) →* ↥(B₀ ⊓ K) := L.subtype.subgroupComap (B₀ ⊓ K)
  have hC := isClosedSubgroupScheme_algebraicRealPointCentralizer G s
  have hLc : IsClosed (L : Set (pt ⟶ G.X)) := isClosed_subgroupSchemeRealPoints G C hC
  have hOpp' : borelThetaIntersection θ P₀ = L := hOpp
  have hLP : L ≤ P₀ := hOpp' ▸ (show borelThetaIntersection θ P₀ ≤ P₀ from inf_le_left)
  have hPK : P₀ ⊓ K ≤ L := hOpp' ▸ (show P₀ ⊓ K ≤ borelThetaIntersection θ P₀ by
    rw [← compactCartanIntersection_eq]; exact inf_le_left)
  have hKC : K ⊓ L = P₀ ⊓ K :=
    le_antisymm (le_inf (inf_le_right.trans hLP) inf_le_left) (le_inf inf_le_right hPK)
  obtain ⟨nL, cL, hLL, hLi, _⟩ := exists_lieGroup_subgroupSchemeRealPoints G C hC hS
  let := cL
  let := hLL
  let Balg : Grp (Over S) := B
  let Cb := algebraicRealPointCentralizer Balg bY
  let q := Cb.arrow ≫ B.arrow
  let I := realGroupHom B.arrow
  let J := realGroupHom Cb.arrow
  have hq : realGroupHom q = I.comp J := MonoidHom.ext fun x ↦ by
    change x ≫ (Cb.arrow ≫ B.arrow).hom.hom = (x ≫ Cb.arrow.hom.hom) ≫ B.arrow.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]
  have hJ : J.range = (Subgroup.centralizer ({s} : Set (pt ⟶ G.X))).comap I := by
    have hIi : Function.Injective I := subgroupSchemePoints_injective G B pt
    rw [show J.range = Subgroup.centralizer ({bY} : Set (pt ⟶ Balg.X)) from
      subgroupSchemePoints_algebraicRealPointCentralizer Balg bY]
    ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
    have hYI' : I bY = s := hYI
    rw [← hYI', ← I.map_mul, ← I.map_mul]
    exact hIi.eq_iff.symm
  have hD : (realGroupHom q).range = B₀ ⊓ L := by
    change _ = I.range ⊓ subgroupSchemePoints G C pt
    rw [hq, MonoidHom.range_comp, hJ, Subgroup.map_comap_eq,
      subgroupSchemePoints_algebraicRealPointCentralizer G s]
  let : IsClosedImmersion B.arrow.hom.hom.left := hB
  let : IsClosedImmersion Cb.arrow.hom.hom.left :=
    isClosedSubgroupScheme_algebraicRealPointCentralizer Balg bY
  let : IsAffine (Cb : Grp (Over S)).X.left := isAffine_of_isAffineHom Cb.arrow.hom.hom.left
  let : Smooth (Cb : Grp (Over S)).X.hom := hSb
  have hqClosed : IsClosedImmersion q.hom.hom.left := by
    change IsClosedImmersion (Cb.arrow.hom.hom.left ≫ B.arrow.hom.hom.left)
    infer_instance
  have hd := exists_lieGroup_realGroupHom_range q hqClosed
  dsimp only at hd
  rw [hD] at hd
  obtain ⟨nD, cD₀, hDL, hDi, hDinj⟩ := hd
  let := cD₀
  let := hDL
  have hf := exists_lieGroup_parabolic_compact_intersection G P₀ s ϑ hϑ hs θ hθ hOpp hS
  rw [← hKC] at hf
  obtain ⟨nF, cF₀, hFL, hFi, hFinj⟩ := hf
  let := cF₀
  let := hFL
  let : CompleteSpace (Fin nD → ℝ) := inferInstance
  let : Group D := Subgroup.toGroup D
  let : Group F := Subgroup.toGroup F
  let eD : D ≃ₜ* ↥(B₀ ⊓ L) := subgroupComapSubtypeInfEquiv B₀ L
  let eF : F ≃ₜ* ↥(K ⊓ L) := subgroupComapSubtypeInfEquiv K L
  obtain ⟨cD, hLieD, heDi⟩ :=
    lieGroup_pullback_of_continuousMulEquiv (V := Fin nD → ℝ) eD
  obtain ⟨cF, hLieF, heFi⟩ :=
    lieGroup_pullback_of_continuousMulEquiv (V := Fin nF → ℝ) eF
  let := cD
  let := cF
  let := hLieD
  let := hLieF
  let hBpoints := subgroupSchemePoints_mono G hBP pt
  have hmem (l : L) : (b l : pt ⟶ G.X) ∈ L ∧ (k l : pt ⟶ G.X) ∈ L := by
    have hkP : (k l : pt ⟶ G.X) ∈ P₀ :=
      inv_mul_eq_of_eq_mul (hBK l).1.symm ▸ P₀.mul_mem (P₀.inv_mem (hBpoints (b l).property)) (hLP l.property)
    have hkL := hPK ⟨hkP, (k l).property⟩
    exact ⟨mul_inv_eq_of_eq_mul (hBK l).1.symm ▸ L.mul_mem l.property (L.inv_mem hkL), hkL⟩
  let b₀ (l : L) : ↥(B₀ ⊓ L) := ⟨b l, (b l).property, (hmem l).1⟩
  let k₀ (l : L) : ↥(K ⊓ L) := ⟨k l, (k l).property, (hmem l).2⟩
  have hbG := (hBi.comp hb).comp hLi
  have hkG := (hKi.comp hk).comp hLi
  have hb₀ : ContMDiff 𝓘(ℝ, Fin nL → ℝ) 𝓘(ℝ, Fin nD → ℝ) ∞ b₀ := fun l ↦
    contMDiffAt_of_comp_of_injective_mfderiv hDi.contMDiffAt (hDinj (b₀ l))
      (hbG.continuous.subtype_mk _).continuousAt hbG.contMDiffAt
  have hk₀ : ContMDiff 𝓘(ℝ, Fin nL → ℝ) 𝓘(ℝ, Fin nF → ℝ) ∞ k₀ := fun l ↦
    contMDiffAt_of_comp_of_injective_mfderiv hFi.contMDiffAt (hFinj (k₀ l))
      (hkG.continuous.subtype_mk _).continuousAt hkG.contMDiffAt
  let bL := eD.symm ∘ b₀
  let kL := eF.symm ∘ k₀
  have hbL (l : L) : qD (bL l) = b l := Subtype.ext rfl
  have hkL (l : L) : (((kL l : F) : L) : pt ⟶ G.X) = k l := rfl
  have hcompact : CompactSpace F := by
    have hKc : IsCompact (K : Set (pt ⟶ G.X)) := isCompact_iff_compactSpace.mpr inferInstance
    apply isCompact_iff_compactSpace.mp
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    change IsCompact (((↑) : L → (pt ⟶ G.X)) '' ((↑) ⁻¹' (K : Set (pt ⟶ G.X))))
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    exact hKc.inter_right hLc
  have hMi : Function.Injective qM := fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥(B₀ ⊓ K) ↦ (z : pt ⟶ G.X)) h))
  have hMs : Function.Surjective qM := fun z ↦
    ⟨⟨⟨z, hPK ⟨hBpoints z.property.1, z.property.2⟩⟩, z.property⟩, Subtype.ext rfl⟩
  let eM := MulEquiv.ofBijective qM ⟨hMi, hMs⟩
  let mL : D →* ↥(D ⊓ F) := eM.symm.toMonoidHom.comp (m.comp qD)
  let : Finite ↥(D ⊓ F) := Finite.of_injective qM hMi
  let : DiscreteTopology ↥(B₀ ⊓ K) := Finite.instDiscreteTopology
  have hqDc : Continuous qD :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have heM : Continuous (eM.symm : ↥(B₀ ⊓ K) → ↥(D ⊓ F)) := continuous_of_discreteTopology
  have hmL : Continuous mL := heM.comp (hm.comp hqDc)
  have hmLproj (x : D) : qM (mL x) = m (qD x) := eM.apply_symm_apply (m (qD x))
  have hretInput (z : ↥(D ⊓ F)) :
      qD (Subgroup.inclusion inf_le_left z) = Subgroup.inclusion inf_le_left (qM z) :=
    Subtype.ext rfl
  have hretL (z : ↥(D ⊓ F)) : mL (Subgroup.inclusion inf_le_left z) = z := by
    apply hMi
    rw [hmLproj, hretInput, hret]
  have hqDs : ContMDiff 𝓘(ℝ, Fin nD → ℝ) 𝓘(ℝ, EB) ∞ qD :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom qD hqDc
  refine ⟨nL, cL, nD, cD, nF, cF, hLL, hLieD, hLieF, hcompact, inferInstance,
    mL, bL, kL, hmL, hretL, hqDs,
    fun z ↦ (congrArg logA (hretInput z)).trans (hlogM (qM z)), heDi.comp hb₀, heFi.comp hk₀,
    ?_, hLi, ⟨cD₀, hDL, hDi⟩, ?_⟩
  · intro l
    refine ⟨Subtype.ext ?_, hMi ?_⟩
    · exact (congrArg₂ (fun x : B₀ ↦ fun y : pt ⟶ G.X ↦ (x : pt ⟶ G.X) * y)
        (hbL l) (hkL l)).trans (hBK l).1
    · rw [hmLproj, hbL, (hBK l).2, map_one]
  let : DiscreteTopology ↥(D ⊓ F) := Finite.instDiscreteTopology
  let : LocallyPathConnectedSpace D := ChartedSpace.locallyPathConnectedSpace (Fin nD → ℝ) D
  let : ContractibleSpace mL.ker := contractible_ker_of_retraction qD R m mL hqDc hR hRret
    (fun x ↦ by rw [← hmLproj, ← map_one qM]; exact hMi.eq_iff.symm) (hRM m hm)
  have hopen : IsOpen (mL.ker : Set D) :=
    (isOpen_discrete ({1} : Set ↥(D ⊓ F))).preimage hmL
  exact ⟨inferInstance, hopen.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace⟩

end Langlands.RealCoveringGroups
