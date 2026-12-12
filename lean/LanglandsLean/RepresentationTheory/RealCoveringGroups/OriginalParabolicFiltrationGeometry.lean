import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Algebra.Polynomial
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootBaseRegularDirection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeCocharacterFiltrations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationGroupComparison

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
set_option maxHeartbeats 3200000 in
/-- The standard parabolic contains the original Borel, and its opposite
intersection is the smooth exponential Levi. Specialization restricts to a
retraction from the Borel to its intersection with the Levi. Along
each specialization curve every continuous map to a totally
disconnected space is constant.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_originalStandardParabolic_levi_retraction
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (B T : Subobject G) (hB_closed : IsClosedSubgroupScheme G B) (hT : IsClosedSubgroupScheme G T)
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
    let Lₛ := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))
    let L := subgroupSchemePoints G Lₛ pt
    Smooth (Lₛ : Grp (Over S)).X.hom ∧ ∃ P : Subobject G, B ≤ P ∧
      let P₀ := subgroupSchemePoints G P pt
      borelThetaIntersection θ P₀ = L ∧
      let B₀ := subgroupSchemePoints G B pt
      let D := B₀.comap L.subtype
      ∃ r : B₀ →* D, Continuous r ∧
        (∀ l : D, r (L.subtype.subgroupComap B₀ l) = l) ∧
        ∀ {M : Type} [TopologicalSpace M] [TotallyDisconnectedSpace M]
          (m : B₀ → M), Continuous m → ∀ x, m (L.subtype.subgroupComap B₀ (r x)) = m x := by
  intro H Lₛ L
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
  haveI hSmooth : Smooth (Lₛ : Grp (Over S)).X.hom :=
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
  let B₀ := subgroupSchemePoints G B pt
  let P₀ := subgroupSchemePoints G P pt
  let j := Subgroup.inclusion (subgroupSchemePoints_mono G hBP pt)
  have hiP : IsClosedEmbedding (realGroupHom P.arrow) :=
    isClosedEmbedding_realPoints_closedImmersion P.arrow.hom.hom
  let eP : (pt ⟶ Q.X) ≃* P₀ := MonoidHom.ofInjective hiP.injective
  let ePt : (pt ⟶ Q.X) ≃ₜ P₀ := eP.toEquiv.toHomeomorphOfIsInducing
    (hiP.toIsEmbedding.codRestrict (P₀ : Set (pt ⟶ G.X)) (fun x ↦ ⟨x, rfl⟩)).isInducing
  let rB : B₀ →* L := (realGroupHom Lₛ.arrow).rangeRestrict.comp
    ((realGroupHom p).comp (eP.symm.toMonoidHom.comp j))
  have hrB : Continuous rB := by
    have hiL : Continuous (realGroupHom Lₛ.arrow) := continuous_realPoints_postcomp Lₛ.arrow.hom.hom
    have hp : Continuous (realGroupHom p) := continuous_realPoints_postcomp p.hom.hom
    exact (hiL.subtype_mk _).comp (hp.comp (ePt.symm.continuous.comp (continuous_subtype_val.subtype_mk _)))
  have hfix (l : B₀.comap L.subtype) : rB (L.subtype.subgroupComap B₀ l) = (l : L) := by
    obtain ⟨y, hy⟩ := (l : L).property
    have hyP : eP (realGroupHom s y) = j (L.subtype.subgroupComap B₀ l) := by
      apply Subtype.ext
      change (y ≫ s.hom.hom) ≫ P.arrow.hom.hom = ((l : L) : pt ⟶ G.X)
      rw [Category.assoc, ← Grp.comp_hom_hom, hs]
      exact hy
    have hyL : realGroupHom p (realGroupHom s y) = y := by
      change (y ≫ s.hom.hom) ≫ p.hom.hom = y
      rw [Category.assoc, ← Grp.comp_hom_hom, hsp]
      rfl
    apply Subtype.ext
    change realGroupHom Lₛ.arrow (realGroupHom p (eP.symm (j (L.subtype.subgroupComap B₀ l)))) = _
    rw [← hyP, eP.symm_apply_apply, hyL]
    exact hy
  have hTB : subgroupSchemePoints G T pt ≤ B₀ := by
    rw [← hCartan, borelThetaIntersection]
    exact inf_le_left
  have hcB (u : ℝˣ) : cocharacterRealMap (c ≫ T.arrow) u ∈ B₀ := by
    apply hTB
    refine ⟨cocharacterRealMap c u, ?_⟩
    rfl
  have hcurve (x : B₀) : ∃ path : ℝ → B₀, Continuous path ∧
      (path 0 : pt ⟶ G.X) = (rB x : pt ⟶ G.X) ∧ path 1 = x := by
    have hx : (x : pt ⟶ G.X) ∈ cocharacterFiltrationStabilizer f m := by
      change (x : pt ⟶ G.X) ∈ cocharacterFiltrationAlgebraPoints f m ℝ
      rw [← hpts ℝ]
      exact (j x).property
    obtain ⟨curve, hconj, hz⟩ := exists_cocharacterFiltrationConjugationCurve
      f m (c ≫ T.arrow) hc ⟨x, hx⟩
    let g (t : ℝ) := specOverHom ℝ (Polynomial.aeval t) ≫ curve
    let : IsClosedImmersion B.arrow.hom.hom.left := hB_closed
    obtain ⟨b, hb⟩ := exists_factor_of_comp_polynomial_infinite_realPoints B.arrow.hom.hom curve
      ({0}ᶜ : Set ℝ) (Set.finite_singleton 0).infinite_compl (fun t ht ↦ by
        let u := Units.mk0 t (fun h ↦ ht (Set.mem_singleton_iff.mpr h))
        change specOverHom ℝ (Polynomial.aeval (u : ℝ)) ≫ curve ∈ B₀
        rw [hconj u]
        exact B₀.mul_mem (B₀.mul_mem (hcB u) x.property) (B₀.inv_mem (hcB u)))
    have hgB (t : ℝ) : g t ∈ B₀ := ⟨specOverHom ℝ (Polynomial.aeval t) ≫ b, by
      change (specOverHom ℝ (Polynomial.aeval t) ≫ b) ≫ B.arrow.hom.hom = g t
      rw [Category.assoc, hb]⟩
    have hg : Continuous g := (continuous_realPoints_iff G.X.left g).mpr fun a ↦ by
      let p := (ΓSpecIso (CommRingCat.of (Polynomial ℝ))).hom (curve.left.appTop a)
      exact p.continuous.congr (fun t ↦ (eval_polynomial_appTop curve t a).symm)
    refine ⟨fun t ↦ ⟨g t, hgB t⟩, hg.subtype_mk _, ?_, Subtype.ext ?_⟩
    · let y := eP.symm (j x)
      have hy : y ≫ P.arrow.hom.hom = (x : pt ⟶ G.X) :=
        congrArg Subtype.val (eP.apply_symm_apply (j x))
      have he : (rB x : pt ⟶ G.X) = y ≫ ((p ≫ s) ≫ P.arrow).hom.hom := by
        change (y ≫ p.hom.hom) ≫ Lₛ.arrow.hom.hom = _
        rw [show (p ≫ s) ≫ P.arrow = p ≫ Lₛ.arrow by rw [Category.assoc, hs],
          Grp.comp_hom_hom, Category.assoc]
      apply injective_generalLinearRealPointHom G.X.left n f
      apply Units.ext
      apply Matrix.ext
      intro i j
      change (generalLinearPointHom G.X.left n ℝ f (g 0)) i j =
        (generalLinearPointHom G.X.left n ℝ f (rB x : pt ⟶ G.X)) i j
      rw [he, hps, hr ℝ y, hy]
      exact hz i j
    · change specOverHom ℝ (Polynomial.aeval ((1 : ℝˣ) : ℝ)) ≫ curve = _
      rw [hconj 1, map_one, one_mul, inv_one, mul_one]
  let R := rB.codRestrict (B₀.comap L.subtype) fun x ↦ by
    obtain ⟨path, _, hzero, _⟩ := hcurve x
    change (rB x : pt ⟶ G.X) ∈ B₀
    exact hzero ▸ (path 0).property
  refine ⟨hSmooth, P, hBP, hOpp, R, hrB.subtype_mk _, fun l ↦ Subtype.ext (hfix l), ?_⟩
  intro M _ _ m hM x
  obtain ⟨path, hpath, hzero, hone⟩ := hcurve x
  have h := TotallyDisconnectedSpace.eq_of_continuous (m ∘ path) (hM.comp hpath) 0 1
  change m (path 0) = m (path 1) at h
  rw [hone, show path 0 = L.subtype.subgroupComap B₀ (R x) from Subtype.ext hzero] at h
  exact h


end Langlands.RealCoveringGroups
