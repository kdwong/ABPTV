import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicLeviRetractions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicKernelInBorel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootBaseRegularDirection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeCocharacterFiltrations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationGroupComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra

/-!
# The original compact intersection and Borel inclusion for a filtration

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme TauCeti Topology
open Langlands.AlgebraicGeometry Langlands.Tori LieAlgebra LieModule
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

set_option backward.isDefEq.respectTransparency false in
/-- For a cocharacter of the original Cartan-stable split torus, the
intersection of the real filtration subgroup with the compact fixed
subgroup has an embedded Lie structure in the original group.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem exists_lieGroup_cocharacterFiltration_compact_intersection
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T)
    (hsplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hstable : ∀ x ∈ subgroupSchemePoints G T pt, θ x ∈ subgroupSchemePoints G T pt)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (c : 𝔾ₘ RR ⟶ (T : Grp (Over S)))
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap (c ≫ T.arrow) u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ))) :
    let C := cocharacterFiltrationAlgebraPoints f m ℝ ⊓ cartanFixedSubgroup θ
    ∃ (k : ℕ) (charts : ChartedSpace (Fin k → ℝ) C),
      let := charts
      LieGroup 𝓘(ℝ, Fin k → ℝ) ∞ C ∧
        ContMDiff 𝓘(ℝ, Fin k → ℝ) (Chart G) ∞ C.subtype ∧
        ∀ x : C, Function.Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) (Chart G) C.subtype x) := by
  let u : ℝˣ := Units.mk0 2 (by norm_num)
  have hu : 1 < (u : ℝ) := by norm_num [u]
  let s := cocharacterRealMap (c ≫ T.arrow) u
  have hInv := cartanInvolution_inverts_stable_splitTorus G T hT hsplit ϑ hϑ θ hreal hstable
  have hs : s ≫ ϑ.hom.hom = s⁻¹ := by
    simp only [s, cocharacterRealMap_apply, Grp.comp_hom_hom, Category.assoc,
      hInv, ← GrpObj.comp_inv]
  have hOpp := borelThetaIntersection_cocharacterFiltration_eq_centralizer
    G T hT hsplit ϑ hϑ θ hreal hstable f m c hc u hu
  have hL := algebraicRealPointCentralizer_smooth_of_diagonal G f s
    (fun j ↦ ((u ^ m j : ℝˣ) : ℝ)) (fun j ↦ Units.ne_zero (u ^ m j)) (hc u)
  exact exists_lieGroup_parabolic_compact_intersection G (cocharacterFiltrationAlgebraPoints f m ℝ)
    s ϑ hϑ hs θ hreal hOpp hL

set_option backward.isDefEq.respectTransparency false in
/-- Under dominance of the imaginary parameter, the original Borel lies
in the original filtration subgroup when their differential images are
the respective positive and nonnegative root sums.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem borel_le_imaginaryParameterFiltration_of_ranges
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [LieAlgebra.IsKilling ℝ (Tangent G)]
    (B P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    [IsAffine (B : Grp (Over S)).X.left] [Smooth (B : Grp (Over S)).X.hom]
    [GeometricallyConnected (B : Grp (Over S)).X.hom]
    [IsAffine (P : Grp (Over S)).X.left] [Smooth (P : Grp (Over S)).X.hom]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (H : a) (ν : a →ₗ[ℝ] ℂ)
    (b : (LieAlgebra.IsKilling.rootSystem a).Base)
    (hdom : ∀ α ∈ b.support, 0 ≤ (ν (LieAlgebra.IsKilling.coroot α.1)).im)
    (hpos : ∀ α : a.root, 0 < α.1 H → b.IsPos α)
    (hBRange : (LieGroups.homLieDifferential (I := Chart (B : Grp (Over S))) (J := Chart G)
      (show (pt ⟶ (B : Grp (Over S)).X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map B.arrow).app (op pt)).hom)).toLinearMap.range =
        a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a α.1.1).toSubmodule)
    (hPRange : (LieGroups.homLieDifferential (I := Chart (P : Grp (Over S))) (J := Chart G)
      (show (pt ⟶ (P : Grp (Over S)).X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map P.arrow).app (op pt)).hom)).toLinearMap.range =
        a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 ≤ (ν (LieAlgebra.IsKilling.coroot α.1)).im},
          (rootSpace a α.1.1).toSubmodule) : B ≤ P := by
  apply subgroupScheme_le_of_realDifferential_range_le B P hP
  rw [hBRange, hPRange]
  refine sup_le le_sup_left (iSup_le fun α ↦ le_sup_of_le_right ?_)
  have hα := (imaginaryParameter_coroot_nonneg_iff_positive_or_vanishing_span a ν b hdom α.1).mpr
    (Or.inl (hpos α.1 α.2))
  exact le_iSup (fun β : {β : a.root // 0 ≤ (ν (LieAlgebra.IsKilling.coroot β.1)).im} ↦
    (rootSpace a β.1.1).toSubmodule) ⟨α.1, hα⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The standard parabolic for a dominant imaginary parameter contains
the original Borel. Its opposite intersection is the exponential Levi,
and its specialization projects to that Levi with connected kernel
contained in the original Borel.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_originalStandardParabolic_levi_retraction
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (B T : Subobject G) (hT : IsClosedSubgroupScheme G T)
    [IsAffine (B : Grp (Over S)).X.left] [Smooth (B : Grp (Over S)).X.hom]
    [GeometricallyConnected (B : Grp (Over S)).X.hom]
    [IsAffine (T : Grp (Over S)).X.left] [Smooth (T : Grp (Over S)).X.hom]
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hCartan : borelThetaIntersection θ (subgroupSchemePoints G B pt) =
      subgroupSchemePoints G T pt)
    [CompactSpace (cartanFixedSubgroup θ)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (Δ : (IsKilling.rootSystem a).Base)
    (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot α.val)).im)
    (Y : a) (hY : ∀ α : Δ.support, 0 < α.val.val Y)
    (ha : (LieGroups.homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
      (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule)
    (hB : (LieGroups.homLieDifferential (I := Chart (B : Grp (Over S))) (J := Chart G)
      (realGroupHom B.arrow)).toLinearMap.range =
        a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule) :
    let H := imaginaryParameterElement a ν
    let L := subgroupSchemePoints G
      (algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))) pt
    ∃ P : Subobject G, B ≤ P ∧
      let P₀ := subgroupSchemePoints G P pt
      borelThetaIntersection θ P₀ = L ∧
      ∃ (hLP : L ≤ P₀) (r : P₀ →* L),
        ConnectedSpace r.ker ∧ Continuous r ∧
        (∀ l : L, r (Subgroup.inclusion hLP l) = l) ∧
        ∀ x : r.ker, ((x : P₀) : pt ⟶ G.X) ∈ subgroupSchemePoints G B pt := by
  intro H L
  let Lₛ := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  have hH : (H : Tangent G) ∈ (LieGroups.homLieDifferential (I := Chart (T : Grp (Over S)))
      (J := Chart G) (realGroupHom T.arrow)).toLinearMap.range := ha.symm ▸ H.property
  obtain ⟨n, f, w, m, c, hf, hm, hline, hc, hcent⟩ :=
    exists_ordered_diagonal_cocharacter_algebraicCentralizer_exp T.arrow hSplit (H : Tangent G) hH
  let : IsClosedImmersion f.hom.hom.left := hf
  obtain ⟨P, hP, hpts⟩ := exists_closedSubgroup_cocharacterFiltration f m
  let Q : Grp (Over S) := P
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine Q.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  obtain ⟨r, _, hr⟩ := exists_cocharacterFiltrationSchemeRetraction f m P hP hpts (c ≫ T.arrow) hc
  let u : ℝˣ := Units.mk0 2 (by norm_num)
  have hu : 1 < (u : ℝ) := by norm_num [u]
  have hcent' : algebraicRealPointCentralizer G (cocharacterRealMap (c ≫ T.arrow) u) = Lₛ :=
    hcent u hu
  have hsplitP := exists_cocharacterFiltrationCentralizerSplitting f m P hP hpts
    (c ≫ T.arrow) u hu (hc u) r hr
  dsimp only at hsplitP
  rw [hcent'] at hsplitP
  obtain ⟨s, p, hs, hps, hsp, _⟩ := hsplitP
  have hclosedL := isClosedSubgroupScheme_algebraicRealPointCentralizer G
    (lieGroupExp (I := Chart G) (H : Tangent G))
  let : IsClosedImmersion Lₛ.arrow.hom.hom.left := hclosedL
  let : IsAffine (Lₛ : Grp (Over S)).X.left := isAffine_of_isAffineHom Lₛ.arrow.hom.hom.left
  let : Smooth (Lₛ : Grp (Over S)).X.hom :=
    algebraicRealPointCentralizer_exp_smooth_of_splitTorus T.arrow hSplit (H : Tangent G) hH
  let : Smooth Q.X.hom := cocharacterFiltration_smooth_of_exponentialCentralizerSplitting
    T.arrow hSplit (H : Tangent G) hH f m P hP hpts r hr s p hps hsp
  let U := equalizerSubobject r (0 : Q ⟶ Q)
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel f m P hP hpts r hr).1
  let : IsAffine (U : Grp (Over S)).X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let : Smooth (U : Grp (Over S)).X.hom := specializationKernel_smooth f m P hP hpts r hr
  have hU := specializationKernel_realDifferential_range_eq_iSup_positiveRootSpace
    a ν f m w hm hline P hP hpts r hr U rfl
  have hPRange := imaginaryParameterFiltration_realDifferential_range_eq_nonnegRoots
    a ν Lₛ rfl (subgroupSchemePoints_algebraicCentralizer_imaginaryParameter T.arrow hSplit a ha ν)
    P.arrow p s hsp hs U (by rw [hps]) hU
  have hpos (α : a.root) : Δ.IsPos α ↔ 0 < α.val Y :=
    rootBase_isPos_iff_of_positive_on_support (IsKilling.rootSystem a) Δ
      (Module.Dual.eval ℝ a Y) (fun β hβ ↦ hY ⟨β, hβ⟩) α
  have hBP := borel_le_imaginaryParameterFiltration_of_ranges B P hP a Y ν Δ hdom
    (fun α ↦ (hpos α).mpr) hB hPRange
  have hθinv : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ]
    rfl
  have hstable (x : pt ⟶ G.X) (hx : x ∈ subgroupSchemePoints G T pt) :
      θ x ∈ subgroupSchemePoints G T pt := by
    rw [← hCartan, mem_borelThetaIntersection_iff θ _ hθinv] at hx ⊢
    exact ⟨hx.2, (hθinv x).symm ▸ hx.1⟩
  have hOpp : borelThetaIntersection θ (subgroupSchemePoints G P pt) = L := by
    rw [hpts ℝ, borelThetaIntersection_cocharacterFiltration_eq_centralizer
      G T hT hSplit ϑ hϑ θ hreal hstable f m c hc u hu, hcent']
  have hr' (D : Type) [CommRing D] [Algebra ℝ D]
      (x : specOver ℝ D ⟶ Q.X) (i k : Fin n) :
      (generalLinearPointHom G.X.left n D f (x ≫ ((p ≫ s) ≫ P.arrow).hom.hom)) i k =
        if m i = m k then (generalLinearPointHom G.X.left n D f (x ≫ P.arrow.hom.hom)) i k else 0 := by
    rw [hps]
    exact hr D x i k
  obtain ⟨hLP, r₀, hrc, hformula, hret, hsc, _⟩ :=
    exists_originalLinearParabolicLeviRetraction f m P hP hpts (c ≫ T.arrow) hc Lₛ hclosedL
      s p hs hsp hr'
  let := hsc
  have hBR (α : a.root) (hα : Δ.IsPos α) :
      (rootSpace a α.val).toSubmodule ≤
        (LieGroups.homLieDifferential (I := Chart (B : Grp (Over S))) (J := Chart G)
          (realGroupHom B.arrow)).toLinearMap.range := by
    rw [hB]
    exact le_sup_of_le_right (le_iSup
      (fun β : {β : a.root // 0 < β.val Y} ↦ (rootSpace a β.val.val).toSubmodule)
      ⟨α, (hpos α).mp hα⟩)
  have hker := originalLeviRetraction_ker_le_borelRadical a ν Δ hdom B hBR f m w hm hline
    P hP hpts (c ≫ T.arrow) hc Lₛ s p hr' r₀ hformula
  exact ⟨P, hBP, hOpp, hLP, r₀, inferInstance, hrc, hret, fun x ↦ hker x x.property⟩

set_option backward.isDefEq.respectTransparency false in
/-- The intersection of the two original covering preimages inherits the
lifted embedded Lie structure of the compact intersection downstairs.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem exists_lieGroup_coverPreimage_compact_intersection
    {G E U W Z : Type*} [Group G] [Group E] [TopologicalSpace G] [TopologicalSpace E]
    [IsTopologicalGroup E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [ChartedSpace W E] [ChartedSpace Z G]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (P K : Subgroup G)
    [ChartedSpace U ↥(P ⊓ K)] [LieGroup 𝓘(ℝ, U) ∞ ↥(P ⊓ K)]
    (hp : IsCoveringMap (C.proj : E → G))
    (hpd : IsLocalDiffeomorph 𝓘(ℝ, W) 𝓘(ℝ, Z) ∞ (C.proj : E → G))
    (hi : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, Z) ∞ (P ⊓ K).subtype)
    (hid : ∀ x : ↥(P ⊓ K), Function.Injective (mfderiv 𝓘(ℝ, U) 𝓘(ℝ, Z) (P ⊓ K).subtype x)) :
    let H := C.preimage P ⊓ C.preimage K
    ∃ charts : ChartedSpace U H,
      let := charts
      LieGroup 𝓘(ℝ, U) ∞ H ∧ ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, W) ∞ H.subtype ∧
        ∀ x : H, Function.Injective (mfderiv 𝓘(ℝ, U) 𝓘(ℝ, W) H.subtype x) := by
  let H := P ⊓ K
  let F (J : Subgroup E) : Prop := ∃ charts : ChartedSpace U J,
    let := charts
    LieGroup 𝓘(ℝ, U) ∞ J ∧ ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, W) ∞ J.subtype ∧
      ∀ x : J, Function.Injective (mfderiv 𝓘(ℝ, U) 𝓘(ℝ, W) J.subtype x)
  have h : F (C.preimage H) := by
    let charts := coverPreimageChartedSpace (V := U) C H hp
    exact ⟨charts, coverPreimage_lieGroup C H hp,
      (coverPreimage_subtype_smoothEmbedding C H hp hpd hi hid).2⟩
  have he : C.preimage H = C.preimage P ⊓ C.preimage K := Subgroup.comap_inf P K C.proj
  exact he ▸ h

end Langlands.RealCoveringGroups
