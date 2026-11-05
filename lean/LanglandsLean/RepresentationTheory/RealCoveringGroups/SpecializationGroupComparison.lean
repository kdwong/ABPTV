import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra

/-!
# Algebraic subgroup comparison for the specialization

The home entry is `unitary_shimura.cocharacter_conjugation`.
Containment of differential images implies containment of subgroup
schemes when the first subgroup is smooth and geometrically connected.
The specialization product transfers smoothness and geometric
connectedness from its factors.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups



local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ

local instance lieInclusion_kernelOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance lieInclusion_kernelGrpObj (Q : Grp (Over S)) : GrpObj (Q.X.left.asOver S) := Q.grp
local instance lieInclusion_kernelTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance lieInclusion_kernelSmooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)

local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance lieInclusion_kernelCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance lieInclusion_kernelLieGroup (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left

local instance lieInclusion_kernelT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance lieInclusion_kernelMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance lieInclusion_kernelFiniteDimensional (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model Q))

private abbrev rmap {H G : Grp (Over S)} (f : H ⟶ G) :
    (pt ⟶ H.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem rmap_smooth {K G : Grp (Over S)}
    [IsAffine K.X.left] [Smooth K.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (i : K ⟶ G) : ContMDiff (Chart K) (Chart G) ∞ (rmap i) := by
  let f := i.hom.hom.left
  let : f.IsOver S := ⟨i.hom.hom.w⟩
  let : IsMonHom (f.asOver S) := by
    change IsMonHom i.hom.hom
    infer_instance
  exact contMDiff_realPointsMap K.X.left f


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A smooth geometrically connected affine real subgroup is contained in
a closed subgroup if a nonempty open set of its real points maps into it.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem subgroupScheme_le_of_open_realPoints_subset
    {G : Grp (Over S)} [IsAffine G.X.left]
    (P Q : Subobject G) (hQ : IsClosedSubgroupScheme G Q)
    [IsAffine (P : Grp (Over S)).X.left] [Smooth (P : Grp (Over S)).X.hom]
    [GeometricallyConnected (P : Grp (Over S)).X.hom]
    {V : Set (pt ⟶ (P : Grp (Over S)).X)} (hV : IsOpen V) (hne : V.Nonempty)
    (hfactor : ∀ x ∈ V, x ≫ P.arrow.hom.hom ∈ subgroupSchemePoints G Q pt) : P ≤ Q := by
  let H := (P : Grp (Over S))
  let K := (Q : Grp (Over S))
  let p := P.arrow.hom.hom.left
  let q := Q.arrow.hom.hom.left
  let : IsClosedImmersion q := hQ
  let : IsAffine K.X.left := isAffine_of_isAffineHom q
  let : GeometricallyConnected (H.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected H.X.hom)
  let A := (Γ(H.X.left, ⊤) : Type)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra RR (H.X.left.asOver S)
  let : IsDomain (ℂ ⊗[ℝ] A) := isDomain_complexification_of_geometricallyConnected H.X.left
  let : IsDomain Γ(H.X.left, ⊤) := Function.Injective.isDomain
    (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] ℂ ⊗[ℝ] A)
    (Algebra.TensorProduct.includeRight_injective Complex.ofReal_injective)
  have hker : RingHom.ker q.appTop.hom ≤ RingHom.ker p.appTop.hom := by
    intro f hf
    change p.appTop f = 0
    apply regular_eq_zero_of_vanish_on_open H.X.left hV hne
    intro x hx
    obtain ⟨y, hy⟩ := (mem_subgroupSchemePoints_iff G Q pt _).mp (hfactor x hx)
    have hpe : realPointsEvaluation G.X.left (x ≫ P.arrow.hom.hom) f =
        realPointsEvaluation H.X.left x (p.appTop f) :=
      realPointsEvaluation_postcomp P.arrow.hom.hom x f
    have hqe : realPointsEvaluation G.X.left (y ≫ Q.arrow.hom.hom) f =
        realPointsEvaluation K.X.left y (q.appTop f) :=
      realPointsEvaluation_postcomp Q.arrow.hom.hom y f
    rw [← hpe, ← hy, hqe, show q.appTop f = 0 from hf]
    simp [realPointsEvaluation]
  have hker' : q.ker ≤ p.ker := by
    rw [ker_of_isAffine, ker_of_isAffine]
    exact Scheme.IdealSheafData.equivOfIsAffine.symm.toOrderIso.monotone hker
  let v₀ := IsClosedImmersion.lift q p hker'
  have hv₀ : v₀ ≫ q = p := IsClosedImmersion.lift_fac q p hker'
  let v : H.X ⟶ K.X := Over.homMk v₀ (by
    change v₀ ≫ K.X.hom = H.X.hom
    rw [← Q.arrow.hom.hom.w, ← Category.assoc, hv₀]
    exact P.arrow.hom.hom.w)
  have hv : v ≫ Q.arrow.hom.hom = P.arrow.hom.hom := by
    apply Over.OverMorphism.ext
    exact hv₀
  let : Mono Q.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map Q.arrow))
  let : IsMonHom v := {
    one_hom := by
      apply (cancel_mono Q.arrow.hom.hom).mp
      rw [Category.assoc, hv, IsMonHom.one_hom, IsMonHom.one_hom]
    mul_hom := by
      apply (cancel_mono Q.arrow.hom.hom).mp
      rw [Category.assoc, hv, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, hv] }
  apply Subobject.le_of_factors
  refine (Subobject.factors_iff _ _).mpr ⟨Grp.homMk v, ?_⟩
  apply Grp.hom_ext
  exact hv

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The Lie inclusion of a smooth geometrically connected affine real
subgroup into a smooth affine closed subgroup implies their algebraic
subgroup inclusion.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem subgroupScheme_le_of_realDifferential_range_le
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (P Q : Subobject G) (hQ : IsClosedSubgroupScheme G Q)
    [IsAffine (P : Grp (Over S)).X.left] [Smooth (P : Grp (Over S)).X.hom]
    [GeometricallyConnected (P : Grp (Over S)).X.hom]
    [IsAffine (Q : Grp (Over S)).X.left] [Smooth (Q : Grp (Over S)).X.hom]
    (hLie : (LieGroups.homLieDifferential (I := Chart (P : Grp (Over S))) (J := Chart G)
        (rmap P.arrow)).toLinearMap.range ≤
      (LieGroups.homLieDifferential (I := Chart (Q : Grp (Over S))) (J := Chart G)
        (rmap Q.arrow)).toLinearMap.range) :
    P ≤ Q := by
  let H := (P : Grp (Over S))
  let K := (Q : Grp (Over S))
  let dP := LieGroups.homLieDifferential (I := Chart H) (J := Chart G) (rmap P.arrow)
  let dQ := LieGroups.homLieDifferential (I := Chart K) (J := Chart G) (rmap Q.arrow)
  obtain ⟨E, hE0, hE1, hE⟩ :=
    exists_lieGroupExp_localHomeomorph (I := Chart H) (G := pt ⟶ H.X)
  have h1 : (1 : pt ⟶ H.X) ∈ E.target := hE1 ▸ E.map_source hE0
  have hfactor (x : pt ⟶ H.X) (hx : x ∈ E.target) :
      ∃ y : pt ⟶ K.X, x ≫ P.arrow.hom.hom = y ≫ Q.arrow.hom.hom := by
    let X := E.symm x
    have hxExp : lieGroupExp (I := Chart H) X = x :=
      (hE (E.map_target hx)).trans (E.right_inv hx)
    obtain ⟨Y, hY⟩ := hLie (show dP X ∈ dP.toLinearMap.range from ⟨X, rfl⟩)
    have hY' : dQ Y = dP X := hY
    refine ⟨lieGroupExp (I := Chart K) Y, ?_⟩
    change rmap P.arrow x = rmap Q.arrow (lieGroupExp (I := Chart K) Y)
    calc
      _ = rmap P.arrow (lieGroupExp (I := Chart H) X) := congrArg (rmap P.arrow) hxExp.symm
      _ = lieGroupExp (I := Chart G) (dP X) := lieGroupExp_naturality _ (rmap_smooth P.arrow) _
      _ = lieGroupExp (I := Chart G) (dQ Y) := congrArg (lieGroupExp (I := Chart G)) hY'.symm
      _ = _ := (lieGroupExp_naturality _ (rmap_smooth Q.arrow) _).symm
  apply subgroupScheme_le_of_open_realPoints_subset P Q hQ E.open_target ⟨1, h1⟩
  intro x hx
  obtain ⟨y, hy⟩ := hfactor x hx
  exact (mem_subgroupSchemePoints_iff G Q pt _).mpr ⟨y, hy.symm⟩


set_option backward.isDefEq.respectTransparency false in
/-- Smooth geometrically connected closed subgroups of the same smooth
affine real algebraic group coincide when their ambient Lie images coincide.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem subgroupScheme_eq_of_realDifferential_range_eq
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (P Q : Subobject G) (hP : IsClosedSubgroupScheme G P) (hQ : IsClosedSubgroupScheme G Q)
    [IsAffine (P : Grp (Over S)).X.left] [Smooth (P : Grp (Over S)).X.hom]
    [GeometricallyConnected (P : Grp (Over S)).X.hom]
    [IsAffine (Q : Grp (Over S)).X.left] [Smooth (Q : Grp (Over S)).X.hom]
    [GeometricallyConnected (Q : Grp (Over S)).X.hom]
    (hLie : (LieGroups.homLieDifferential (I := Chart (P : Grp (Over S))) (J := Chart G)
        (rmap P.arrow)).toLinearMap.range =
      (LieGroups.homLieDifferential (I := Chart (Q : Grp (Over S))) (J := Chart G)
        (rmap Q.arrow)).toLinearMap.range) :
    P = Q :=
  le_antisymm (subgroupScheme_le_of_realDifferential_range_le P Q hQ hLie.le)
    (subgroupScheme_le_of_realDifferential_range_le Q P hP hLie.ge)

set_option backward.isDefEq.respectTransparency false in
/-- A split specialization with smooth kernel and Levi has a smooth
filtration group.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem specialization_smooth
    {K L : Grp (Over S)} (r : K ⟶ K) (s : L ⟶ K) (p : K ⟶ L)
    (hps : p ≫ s = r) (hsp : s ≫ p = 𝟙 L)
    [Smooth L.X.hom]
    [Smooth ((equalizerSubobject r (0 : K ⟶ K) : Subobject K) : Grp (Over S)).X.hom] :
    Smooth K.X.hom := by
  let U := ((equalizerSubobject r (0 : K ⟶ K) : Subobject K) : Grp (Over S))
  obtain ⟨E, _, _⟩ := exists_specializationKernel_productIso r s p hps hsp
  let e : U.X ⊗ L.X ≅ K.X :=
    (CartesianMonoidalCategory.tensorLeftIsoProd U.X).app L.X ≪≫ E
  let : Smooth U.X.hom := inferInstanceAs (Smooth U.X.hom)
  have hsmooth : Smooth (U.X ⊗ L.X).hom := by
    change Smooth (Limits.pullback.fst U.X.hom L.X.hom ≫ U.X.hom)
    infer_instance
  let : IsIso e.hom.left := Functor.map_isIso (Over.forget S) e.hom
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) e.hom.left, e.hom.w]
  exact hsmooth

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A split specialization with smooth geometrically connected kernel
and Levi has a smooth geometrically connected filtration group.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem specialization_smooth_and_geometricallyConnected
    {K L : Grp (Over S)} (r : K ⟶ K) (s : L ⟶ K) (p : K ⟶ L)
    (hps : p ≫ s = r) (hsp : s ≫ p = 𝟙 L)
    [Smooth L.X.hom] [GeometricallyConnected L.X.hom]
    [Smooth ((equalizerSubobject r (0 : K ⟶ K) : Subobject K) : Grp (Over S)).X.hom]
    [GeometricallyConnected
      ((equalizerSubobject r (0 : K ⟶ K) : Subobject K) : Grp (Over S)).X.hom] :
    Smooth K.X.hom ∧ GeometricallyConnected K.X.hom := by
  let U := (equalizerSubobject r (0 : K ⟶ K) : Grp (Over S))
  obtain ⟨E, _, _⟩ := exists_specializationKernel_productIso r s p hps hsp
  let e : U.X ⊗ L.X ≅ K.X :=
    (CartesianMonoidalCategory.tensorLeftIsoProd U.X).app L.X ≪≫ E
  let f := Limits.pullback.fst U.X.hom L.X.hom
  let : Smooth U.X.hom := inferInstanceAs (Smooth U.X.hom)
  let : GeometricallyConnected U.X.hom := inferInstanceAs (GeometricallyConnected U.X.hom)
  let : Smooth f := inferInstanceAs (Smooth (Limits.pullback.fst U.X.hom L.X.hom))
  let : GeometricallyConnected f :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.fst U.X.hom L.X.hom))
  have hconnected : GeometricallyConnected (U.X ⊗ L.X).hom := by
    change GeometricallyConnected (f ≫ U.X.hom)
    exact GeometricallyConnected.comp f U.X.hom
  let : IsIso e.hom.left := Functor.map_isIso (Over.forget S) e.hom
  let : (MorphismProperty.RespectsIso (@GeometricallyConnected)) := by
    rw [GeometricallyConnected.eq_geometrically]
    infer_instance
  refine ⟨specialization_smooth r s p hps hsp, ?_⟩
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyConnected) e.hom.left,
    e.hom.w]
  exact hconnected

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A cocharacter filtration whose block-diagonal specialization splits
through the algebraic centralizer of the split-torus exponential is smooth.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem cocharacterFiltration_smooth_of_exponentialCentralizerSplitting
    {A G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) (hA : Langlands.Tori.IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (rmap j)).toLinearMap.range)
    {d : ℕ} (ρ : G ⟶ GeneralLinear.groupScheme ℝ d) [IsClosedImmersion ρ.hom.hom.left]
    (m : Fin d → ℤ) (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints ρ m B)
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin d),
      (generalLinearPointHom G.X.left d B ρ (x ≫ (r ≫ P.arrow).hom.hom)) i k =
        if m i = m k then (generalLinearPointHom G.X.left d B ρ (x ≫ P.arrow.hom.hom)) i k else 0) :
    let L := (algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H) : Grp (Over S))
    ∀ (s : L ⟶ (P : Grp (Over S))) (p : (P : Grp (Over S)) ⟶ L),
      p ≫ s = r → s ≫ p = 𝟙 L → Smooth (P : Grp (Over S)).X.hom := by
  intro L s p hps hsp
  let : Smooth L.X.hom := algebraicRealPointCentralizer_exp_smooth_of_splitTorus j hA H hH
  let U := ((equalizerSubobject r 0 : Subobject (P : Grp (Over S))) : Grp (Over S))
  let : Smooth U.X.hom := specializationKernel_smooth ρ m P hP hpoints r hr
  exact specialization_smooth r s p hps hsp

end Langlands.RealCoveringGroups
