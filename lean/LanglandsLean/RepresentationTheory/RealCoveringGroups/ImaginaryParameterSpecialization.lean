import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointVariation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentMorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationScheme
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanExponentialDeterminant
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentRealExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitExtensionModular
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The differential of specialization on a normal unipotent subgroup

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme TauCeti
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold Matrix.Norms.Operator
namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local instance normalRestrictionOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance normalRestrictionGrpObj (G : Grp (Over S)) :
    GrpObj (G.X.left.asOver S) := G.grp

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by an original real point restricts to a group
endomorphism of a normal subgroup scheme.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_conjugation_restriction_of_normal {K : Grp (Over S)}
    (N : Subobject K) (hN : IsNormalSubgroupScheme K N) (p : points ℝ K.X.left ℝ) :
    ∃ c : (N : Grp (Over S)) ⟶ (N : Grp (Over S)),
      c.hom.hom ≫ N.arrow.hom.hom =
        N.arrow.hom.hom ≫ conjugationByRealPoint K.X.left p := by
  let H := (N : Grp (Over S))
  let i := N.arrow.hom.hom
  let j : H ⟶ K := N.arrow ≫ Grp.homMk (conjugationByRealPoint K.X.left p)
  have hi : i ∈ subgroupSchemePoints K N H.X :=
    (mem_subgroupSchemePoints_iff K N H.X i).mpr ⟨𝟙 _, by simp [i]⟩
  have h := (hN H.X).conj_mem i hi (realBaseStructureMap H.X ≫ p)
  rw [← comp_conjugationByRealPoint] at h
  obtain ⟨v, hv⟩ := (mem_subgroupSchemePoints_iff K N H.X _).mp h
  have hv' : v ≫ i = j.hom.hom := by
    change v ≫ N.arrow.hom.hom = i ≫ conjugationByRealPoint K.X.left p
    exact hv
  let : Mono i := inferInstanceAs (Mono ((Grp.forget (Over S)).map N.arrow))
  let : IsMonHom v := {
    one_hom := by
      apply (cancel_mono i).mp
      rw [Category.assoc, hv', IsMonHom.one_hom, IsMonHom.one_hom]
    mul_hom := by
      apply (cancel_mono i).mp
      rw [Category.assoc, hv', IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, hv'] }
  exact ⟨Grp.homMk v, hv⟩

local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance normalTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance normalSmooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)
local instance normalCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance normalLieGroup (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance normalT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance normalMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance normalFiniteDimensional (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model Q))

private abbrev realHom {H G : Grp (Over S)} (f : H ⟶ G) :
    (pt ⟶ H.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (Opposite.op pt)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem realHom_smooth {H G : Grp (Over S)}
    [IsAffine H.X.left] [Smooth H.X.hom] [IsAffine G.X.left] [Smooth G.X.hom] (f : H ⟶ G) :
    ContMDiff (Chart H) (Chart G) ∞ (realHom f) := by
  let u := f.hom.hom.left
  let : u.IsOver S := ⟨f.hom.hom.w⟩
  let : IsMonHom (u.asOver S) := by
    change IsMonHom f.hom.hom
    infer_instance
  exact contMDiff_realPointsMap H.X.left u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Conjugation by a real point of the ambient group gives a smooth
automorphism of the real points of a normal subgroup. Its differential
intertwines with the ambient adjoint action after any smooth real
algebraic realization of the composite inclusion.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_smooth_conjugation_realPoints_of_normal {K G : Grp (Over S)}
    [IsAffine G.X.left] [Smooth G.X.hom] (N : Subobject K)
    [IsAffine (N : Grp (Over S)).X.left] [Smooth (N : Grp (Over S)).X.hom]
    (hN : IsNormalSubgroupScheme K N) (f : K ⟶ G) (p : pt ⟶ K.X) :
    let H := (N : Grp (Over S))
    let q := realHom (N.arrow ≫ f)
    let D := LieGroups.homLieDifferential (I := Chart H) (J := Chart G) q
    ∃ c : (pt ⟶ H.X) ≃ₜ* (pt ⟶ H.X),
      ContMDiff (Chart H) (Chart H) ∞ c ∧ ContMDiff (Chart H) (Chart H) ∞ c.symm ∧
      (∀ x : pt ⟶ H.X, realHom N.arrow (c x) = MulAut.conj p (realHom N.arrow x)) ∧
      ∀ v : Tangent H, D (LieGroups.homLieDifferential (I := Chart H) (J := Chart H)
        c.toMulEquiv.toMonoidHom v) = LieGroups.lieAdjoint (I := Chart G) (realHom f p) (D v) := by
  let H := (N : Grp (Over S))
  let i := realHom N.arrow
  have hi : Function.Injective i := subgroupSchemePoints_injective K N pt
  obtain ⟨c, hc⟩ := exists_conjugation_restriction_of_normal N hN p
  obtain ⟨d, hd⟩ := exists_conjugation_restriction_of_normal N hN p⁻¹
  have hpoint (g : pt ⟶ K.X) (b : H ⟶ H)
      (hb : b.hom.hom ≫ N.arrow.hom.hom =
        N.arrow.hom.hom ≫ conjugationByRealPoint K.X.left g)
      (x : pt ⟶ H.X) : i (realHom b x) = MulAut.conj g (i x) := by
    change (x ≫ b.hom.hom) ≫ N.arrow.hom.hom = _
    rw [Category.assoc, hb, ← Category.assoc, realPoint_comp_conjugationByRealPoint]
    rfl
  let e : (pt ⟶ H.X) ≃* (pt ⟶ H.X) := {
    toFun := realHom c
    invFun := realHom d
    left_inv := fun x ↦ hi (by
      rw [hpoint p⁻¹ d hd, hpoint p c hc]
      simp [MulAut.conj_apply, mul_assoc])
    right_inv := fun x ↦ hi (by
      rw [hpoint p c hc, hpoint p⁻¹ d hd]
      simp [MulAut.conj_apply, mul_assoc])
    map_mul' := (realHom c).map_mul }
  have hs := realHom_smooth c
  have ht := realHom_smooth d
  let C : (pt ⟶ H.X) ≃ₜ* (pt ⟶ H.X) := {
    toMulEquiv := e
    continuous_toFun := hs.continuous
    continuous_invFun := ht.continuous }
  refine ⟨C, hs, ht, hpoint p c hc, ?_⟩
  intro v
  let q := realHom (N.arrow ≫ f)
  have hq := realHom_smooth (N.arrow ≫ f)
  let g := (MulAut.conj (realHom f p)).toMonoidHom
  have hg := LieGroups.contMDiff_conjugation (I := Chart G) (realHom f p)
  have hcomp : q.comp (realHom c) = g.comp q := by
    apply MonoidHom.ext
    intro x
    change realHom f (i (realHom c x)) =
      MulAut.conj (realHom f p) (realHom f (i x))
    rw [hpoint p c hc]
    simp [MulAut.conj_apply]
  have hl := LieGroups.homLieDifferential_comp (I := Chart H) (J := Chart H) (L := Chart G)
    (realHom c) q hs hq
  have hr := LieGroups.homLieDifferential_comp (I := Chart H) (J := Chart G) (L := Chart G)
    q g hq hg
  rw [hcomp, hr] at hl
  exact (congrArg (fun D : Model H →L[ℝ] Model G ↦ D v) hl).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- For a normal subgroup scheme, the image of the differential of its
composite with a group morphism is stable under the adjoint action of
the image of every real point of the ambient group.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem adjoint_mem_range_realPointDifferential_of_normal {K G : Grp (Over S)}
    [IsAffine G.X.left] [Smooth G.X.hom] (N : Subobject K)
    [IsAffine (N : Grp (Over S)).X.left] [Smooth (N : Grp (Over S)).X.hom]
    (hN : IsNormalSubgroupScheme K N) (f : K ⟶ G) (p : pt ⟶ K.X)
    (x : Tangent G)
    (hx : x ∈ (LieGroups.homLieDifferential (I := Chart (N : Grp (Over S)))
      (J := Chart G) (realHom (N.arrow ≫ f))).toLinearMap.range) :
    LieGroups.lieAdjoint (I := Chart G) (realHom f p) x ∈
      (LieGroups.homLieDifferential (I := Chart (N : Grp (Over S)))
        (J := Chart G) (realHom (N.arrow ≫ f))).toLinearMap.range := by
  obtain ⟨c, _, _, _, hc⟩ := exists_smooth_conjugation_realPoints_of_normal N hN f p
  obtain ⟨v, rfl⟩ := hx
  exact ⟨_, hc v⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The differential of specialization on a smooth normal unipotent
subgroup vanishes when the real image of specialization is the
centralizer of the imaginary parameter and specialization has a section.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem imaginaryParameterSpecialization_differential_eq_zero
    {K G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [LieAlgebra.IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (N : Subobject K) [IsAffine (N : Grp (Over S)).X.left] [Smooth (N : Grp (Over S)).X.hom]
    (hN : IsNormalSubgroupScheme K N)
    (hU : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ (N : Grp (Over S)).X.left)
    (L : Subobject G) (hL : subgroupSchemePoints G L pt = imaginaryParameterGroupCentralizer a ν)
    (p : K ⟶ (L : Grp (Over S))) (s : (L : Grp (Over S)) ⟶ K) (hsp : s ≫ p = 𝟙 _) :
    LieGroups.homLieDifferential (I := Chart (N : Grp (Over S))) (J := Chart G)
      (realHom (N.arrow ≫ p ≫ L.arrow)) = 0 := by
  let H := (N : Grp (Over S))
  let f := p ≫ L.arrow
  let q := realHom (N.arrow ≫ f)
  have hq := realHom_smooth (N.arrow ≫ f)
  let d := LieGroups.homLieDifferential (I := Chart H) (J := Chart G) q
  let V := d.toLinearMap.range
  have hqL : q.range ≤ imaginaryParameterGroupCentralizer a ν := by
    rintro y ⟨x, rfl⟩
    rw [← hL]
    exact (mem_subgroupSchemePoints_iff G L pt _).mpr
      ⟨x ≫ (N.arrow ≫ p).hom.hom, by simp only [f, q, Grp.comp_hom_hom, Category.assoc]; rfl⟩
  have hV : V ≤ (imaginaryParameterCentralizer a ν).toSubmodule := by
    rintro _ ⟨x, rfl⟩
    have hx := LieGroups.subgroupTangentSet_mono (I := Chart G) hqL
      (LieGroups.homLieDifferential_mem_subgroupTangentSet_range q hq x)
    rw [subgroupTangentSet_imaginaryParameterGroupCentralizer_realPoints G.X.left a ν] at hx
    exact hx
  obtain ⟨n, ρ₀, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := ρ₀
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  let : Finite ρ.ker := by
    rw [ρ.ker_eq_bot_iff.mpr hρi]
    infer_instance
  obtain ⟨_, hderiv⟩ := continuous_lieAdjoint_and_hasDerivAt_of_injective_differential
    ρ hρ (injective_mfderiv_of_finite_ker ρ hρ)
  have hideal (x : Tangent G) (hx : x ∈ imaginaryParameterCentralizer a ν)
      (y : Tangent G) (hy : y ∈ V) : ⁅x, y⁆ ∈ V := by
    let curve (t : ℝ) := LieGroups.lieAdjoint (I := Chart G) (lieGroupExp (I := Chart G) (t • x)) y
    have hc (t : ℝ) : curve t ∈ V := by
      let g := lieGroupExp (I := Chart G) (t • x)
      have hg : g ∈ imaginaryParameterGroupCentralizer a ν := by
        rw [imaginaryParameterGroupCentralizer, Subgroup.mem_centralizer_iff]
        rintro _ ⟨u, rfl⟩
        change ⁅(imaginaryParameterElement a ν : Tangent G), x⁆ = 0 at hx
        exact commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hρi _ _ (by
          rw [smul_lie, lie_smul, hx, smul_zero, smul_zero])
      rw [← hL] at hg
      obtain ⟨z, hz⟩ := (mem_subgroupSchemePoints_iff G L pt g).mp hg
      have hzg : realHom f (z ≫ s.hom.hom) = g := by
        change (z ≫ s.hom.hom) ≫ f.hom.hom = g
        rw [Category.assoc, show s.hom.hom ≫ f.hom.hom = L.arrow.hom.hom by
          have he : s ≫ f = L.arrow := by
            change s ≫ p ≫ L.arrow = L.arrow
            rw [← Category.assoc, hsp, Category.id_comp]
          exact congrArg (fun e ↦ e.hom.hom) he]
        exact hz
      have hh := adjoint_mem_range_realPointDifferential_of_normal N hN f (z ≫ s.hom.hom) y hy
      rw [hzg] at hh
      exact hh
    have hclosed : IsClosed {z : Model G | (show Tangent G from z) ∈ V} :=
      V.closed_of_finiteDimensional
    have hd : HasDerivAt (fun t : ℝ ↦ (curve t : Model G)) ((⁅x, y⁆ : Tangent G) : Model G) 0 :=
      hderiv x y
    apply hclosed.mem_of_tendsto hd.tendsto_slope
    apply Filter.Eventually.of_forall
    intro t
    rw [slope_def_module]
    exact V.smul_mem ((t - 0)⁻¹) (V.sub_mem (hc t) (hc 0))
  have hnil (x : Tangent G) (hx : x ∈ V) : IsNilpotent (LieAlgebra.ad ℝ (Tangent G) x) := by
    obtain ⟨v, rfl⟩ := hx
    let u := (N.arrow ≫ f).hom.hom.left
    let : u.IsOver S := ⟨(N.arrow ≫ f).hom.hom.w⟩
    let : IsMonHom (u.asOver S) := by
      change IsMonHom (N.arrow ≫ f).hom.hom
      infer_instance
    exact isNilpotent_ad_of_unipotent_realPointDifferential G.X.left H.X.left hU u v
  have hz := imaginaryParameterCentralizer_ideal_eq_bot_of_isNilpotent_ad a ν V hV hideal hnil
  change d = 0
  exact ContinuousLinearMap.coe_injective (LinearMap.range_eq_bot.mp hz)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The specialization kernel is the unipotent radical when its centralizer
splitting has the specified real points and the kernel itself is a smooth
geometrically connected closed normal unipotent subgroup.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem imaginaryParameterSpecialization_isUnipotentRadical
    {K G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [LieAlgebra.IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) (hL : subgroupSchemePoints G L pt = imaginaryParameterGroupCentralizer a ν)
    (p : K ⟶ (L : Grp (Over S))) (s : (L : Grp (Over S)) ⟶ K) (hsp : s ≫ p = 𝟙 _)
    (r : K ⟶ K) (hr : p ≫ s = r)
    (hU : Langlands.ReductiveGroups.IsSmoothConnectedUnipotentSubgroup ℝ K
      (equalizerSubobject r (0 : K ⟶ K)) ∧
      IsNormalSubgroupScheme K (equalizerSubobject r (0 : K ⟶ K))) :
    Langlands.ReductiveGroups.IsUnipotentRadical ℝ K (equalizerSubobject r (0 : K ⟶ K)) := by
  refine ⟨hU, ?_⟩
  rintro N ⟨⟨hN, hUn⟩, hn⟩
  let H := (N : Grp (Over S))
  let : Smooth H.X.hom := hN.2.1
  let : Smooth ((N : Grp (Over S)).X.left ↘ S) := hN.2.1
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  let : IsAffineHom H.X.hom := hN.2.2.1
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : IsAlgebraicGroup H.X.left S := hN.2.toIsAlgebraicGroup
  let : IsAlgebraicGroup G.X.left S := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := isAffineHom_of_isAffine _ }
    toLocallyOfFiniteType := inferInstanceAs (LocallyOfFiniteType G.X.hom) }
  have hd := imaginaryParameterSpecialization_differential_eq_zero a ν N hn hUn L hL p s hsp
  let q := N.arrow ≫ p ≫ L.arrow
  let f := q.hom.hom.left
  let : f.IsOver S := ⟨q.hom.hom.w⟩
  let : IsMonHom (f.asOver S) := by
    change IsMonHom q.hom.hom
    infer_instance
  have hq : q = 0 := unipotent_morphism_eq_zero_of_zero_realDifferential hUn f hd
  have hp : N.arrow ≫ p = 0 := by
    apply (cancel_mono L.arrow).mp
    simpa only [Category.assoc, zero_comp] using hq
  apply Subobject.le_of_factors
  apply equalizerSubobject_factors
  rw [← hr, ← Category.assoc, hp, zero_comp, comp_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- For the cocharacter filtration attached to an imaginary parameter of
the split Cartan, the kernel of block-diagonal specialization is the
unipotent radical of the actual filtration subgroup scheme.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltration_imaginaryParameterRadical
    {A G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) [IsClosedImmersion j.hom.hom.left] (hA : Langlands.Tori.IsSplitTorus ℝ A)
    [LieAlgebra.IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℝ a (Tangent G)]
    (ha : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (realHom j)).toLinearMap.range = a.toSubmodule)
    (ν : a →ₗ[ℝ] ℂ) :
    ∃ (d : ℕ) (ρ : G ⟶ GeneralLinear.groupScheme ℝ d) (m : Fin d → ℤ)
      (c : Langlands.AlgebraicGeometry.𝔾ₘ RR ⟶ A) (P : Subobject G),
      IsClosedImmersion ρ.hom.hom.left ∧
      (∀ u : ℝˣ, (generalLinearRealPointHom G.X.left d ρ (Langlands.Tori.cocharacterRealMap (c ≫ j) u) :
        Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ))) ∧
      IsClosedSubgroupScheme G P ∧
      (∀ (B : Type) [CommRing B] [Algebra ℝ B],
        subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints ρ m B) ∧
      ∃ r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)),
        (∀ (B : Type) [CommRing B] [Algebra ℝ B]
          (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin d),
          (generalLinearPointHom G.X.left d B ρ (x ≫ (r ≫ P.arrow).hom.hom)) i k =
            if m i = m k then
              (generalLinearPointHom G.X.left d B ρ (x ≫ P.arrow.hom.hom)) i k else 0) ∧
        Langlands.ReductiveGroups.IsUnipotentRadical ℝ (P : Grp (Over S))
          (equalizerSubobject r (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))) := by
  let H : Tangent G := imaginaryParameterElement a ν
  have hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (realHom j)).toLinearMap.range := by
    rw [ha]
    exact (imaginaryParameterElement a ν).property
  obtain ⟨d, ρ, m, c, P, hρ, hc, hP, hpoints, r, hr, s, p, _, hps, hsp, _⟩ :=
    exists_cocharacterFiltration_exponentialCentralizerSplitting j hA H hH
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  let : LocallyOfFiniteType G.X.hom := inferInstance
  have hU := specializationKernel_isSmoothConnectedNormalUnipotentSubgroup
    ρ m P hP hpoints (c ≫ j) hc r hr
  have hL := subgroupSchemePoints_algebraicCentralizer_imaginaryParameter j hA a ha ν
  exact ⟨d, ρ, m, c, P, hρ, hc, hP, hpoints, r, hr,
    imaginaryParameterSpecialization_isUnipotentRadical a ν _ hL p s hsp r hps hU⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Multiplication in the kernel and the section of specialization is a
homeomorphism on the original real points.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_specializationKernel_realPointsHomeomorph {K L : Grp (Over S)}
    [IsAffine K.X.left] (r : K ⟶ K) (s : L ⟶ K) (p : K ⟶ L)
    (hps : p ≫ s = r) (hsp : s ≫ p = 𝟙 L) :
    let U := equalizerSubobject r (0 : K ⟶ K)
    ∃ e : ((pt ⟶ (U : Grp (Over S)).X) × (pt ⟶ L.X)) ≃ₜ (pt ⟶ K.X),
      (∀ x y, e (x,y) = (x ≫ U.arrow.hom.hom) * (y ≫ s.hom.hom)) ∧
      ∀ g, (e.symm g).2 = g ≫ p.hom.hom := by
  let U := equalizerSubobject r (0 : K ⟶ K)
  let H := (U : Grp (Over S))
  obtain ⟨E, hE, hEp⟩ := exists_specializationKernel_productIso r s p hps hsp
  let F (z : (pt ⟶ H.X) × (pt ⟶ L.X)) : pt ⟶ K.X :=
    Limits.prod.lift z.1 z.2 ≫ E.hom
  let I (g : pt ⟶ K.X) : (pt ⟶ H.X) × (pt ⟶ L.X) :=
    (g ≫ E.inv ≫ Limits.prod.fst, g ≫ E.inv ≫ Limits.prod.snd)
  have hF (x : pt ⟶ H.X) (y : pt ⟶ L.X) :
      F (x,y) = (x ≫ U.arrow.hom.hom) * (y ≫ s.hom.hom) := by
    change Limits.prod.lift x y ≫ E.hom = _
    rw [hE, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      Limits.prod.lift_fst, Limits.prod.lift_snd]
  have hIF : Function.LeftInverse I F := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change (Limits.prod.lift x y ≫ E.hom) ≫ E.inv ≫ Limits.prod.fst = x
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Limits.prod.lift_fst]
    · change (Limits.prod.lift x y ≫ E.hom) ≫ E.inv ≫ Limits.prod.snd = y
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact Limits.prod.lift_snd x y
  have hFI : Function.RightInverse I F := by
    intro g
    have h : Limits.prod.lift (g ≫ E.inv ≫ Limits.prod.fst)
        (g ≫ E.inv ≫ Limits.prod.snd) = g ≫ E.inv := by
      apply Limits.prod.hom_ext <;> simp only [Limits.prod.lift_fst, Limits.prod.lift_snd,
        Category.assoc]
    change Limits.prod.lift _ _ ≫ E.hom = g
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let : IsTopologicalGroup (pt ⟶ K.X) := realPoints_isTopologicalGroup (G := K.X.left)
  have hcF : Continuous F := by
    have hi : Continuous (fun x : pt ⟶ H.X ↦ x ≫ U.arrow.hom.hom) :=
      continuous_realPoints_postcomp U.arrow.hom.hom
    have hs : Continuous (fun y : pt ⟶ L.X ↦ y ≫ s.hom.hom) :=
      continuous_realPoints_postcomp s.hom.hom
    convert (hi.comp continuous_fst).mul (hs.comp continuous_snd) using 1
    funext z
    exact hF z.1 z.2
  have hcI : Continuous I := by
    let q₁ : K.X ⟶ H.X := E.inv ≫ Limits.prod.fst
    let q₂ : K.X ⟶ L.X := E.inv ≫ Limits.prod.snd
    have h₁ : Continuous (fun g : pt ⟶ K.X ↦ g ≫ q₁) :=
      continuous_realPoints_postcomp (G := K.X.left) (H := H.X.left) q₁
    have h₂ : Continuous (fun g : pt ⟶ K.X ↦ g ≫ q₂) :=
      continuous_realPoints_postcomp (G := K.X.left) (H := L.X.left) q₂
    exact h₁.prodMk h₂
  refine ⟨⟨⟨F,I,hIF,hFI⟩,hcF,hcI⟩, hF, ?_⟩
  intro g
  change g ≫ E.inv ≫ Limits.prod.snd = _
  rw [hEp]

section RestrictedCartanHaar

open MeasureTheory LieAlgebra LieModule
open scoped ENNReal

local instance restrictedCartanHaarTopology (Q : Grp (Over S)) [IsAffine Q.X.left]
    [Smooth Q.X.hom] : IsTopologicalGroup (pt ⟶ Q.X) :=
  realPoints_isTopologicalGroup (G := Q.X.left)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Suppose that a smooth normal unipotent subgroup embeds as a closed
subgroup of a smooth affine real algebraic group and that the image of its
Lie algebra is a sum of distinct root spaces for a split Cartan subalgebra.
Conjugation by a real point mapping to the exponential of a Cartan vector
scales Haar measure on the unipotent subgroup by the exponential of the
sum of the corresponding roots evaluated on that vector.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_mulEquivHaarChar_conjugation_eq_exp_sum_roots
    {K G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    {RootIndex : Type*} [Fintype RootIndex] (α : RootIndex → a.root) (hα : Function.Injective α) (Y : a)
    (N : Subobject K) [IsAffine (N : Grp (Over S)).X.left]
    [Smooth (N : Grp (Over S)).X.hom] (hN : IsNormalSubgroupScheme K N)
    (hU : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ
      (N : Grp (Over S)).X.left)
    [MeasurableSpace (pt ⟶ (N : Grp (Over S)).X)]
    [BorelSpace (pt ⟶ (N : Grp (Over S)).X)]
    [LocallyCompactSpace (pt ⟶ (N : Grp (Over S)).X)]
    [SecondCountableTopology (pt ⟶ (N : Grp (Over S)).X)]
    (mE : Measure (Model (N : Grp (Over S)))) [mE.IsAddHaarMeasure]
    (f : K ⟶ G) [IsClosedImmersion (N.arrow ≫ f).hom.hom.left]
    (p : pt ⟶ K.X) (hp : realHom f p = lieGroupExp (I := Chart G) (Y : Tangent G))
    (hV : (LieGroups.homLieDifferential (I := Chart (N : Grp (Over S)))
      (J := Chart G) (realHom (N.arrow ≫ f))).toLinearMap.range =
        ⨆ i, (rootSpace a (α i).1).toSubmodule) :
    let H := (N : Grp (Over S))
    ∃ c : (pt ⟶ H.X) ≃ₜ* (pt ⟶ H.X),
      ContMDiff (Chart H) (Chart H) ∞ c ∧
      (∀ x : pt ⟶ H.X, realHom N.arrow (c x) = MulAut.conj p (realHom N.arrow x)) ∧
      (mulEquivHaarChar c : ℝ≥0∞) = ENNReal.ofReal (Real.exp (∑ i, (α i).1 Y)) := by
  let H := (N : Grp (Over S))
  obtain ⟨c, hc, hci, hpoint, hDiff⟩ := exists_smooth_conjugation_realPoints_of_normal N hN f p
  refine ⟨c, hc, hpoint, ?_⟩
  let q := N.arrow ≫ f
  let j := q.hom.hom.left
  let : j.IsOver S := ⟨q.hom.hom.w⟩
  let : IsMonHom (j.asOver S) := by
    change IsMonHom q.hom.hom
    infer_instance
  let D := (LieGroups.homLieDifferential (I := Chart H) (J := Chart G) (realHom q)).toLinearMap
  have hDi : Function.Injective D := injective_mfderiv_realPointsMap_one H.X.left j
  let E := LinearEquiv.ofInjective D hDi
  let A := (LieGroups.homLieDifferential (I := Chart H) (J := Chart H)
    c.toMulEquiv.toMonoidHom).toLinearMap
  obtain ⟨n, ρ₀, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := ρ₀
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  let : Finite ρ.ker := by
    rw [ρ.ker_eq_bot_iff.mpr hρi]
    infer_instance
  obtain ⟨hstable, hdet⟩ := exists_det_adjoint_cartanExp_eq_exp_sum_roots a ρ hρ
    (injective_mfderiv_of_finite_ker ρ hρ) α hα D.range hV Y
  let T := (LieGroups.lieAdjoint (I := Chart G) (lieGroupExp (I := Chart G)
    (Y : Tangent G))).toLinearMap
  have hconj : (E : _ →ₗ[ℝ] _) ∘ₗ A ∘ₗ (E.symm : _ →ₗ[ℝ] _) = T.restrict hstable := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change D (A (E.symm x)) = T x
    have hx : D (E.symm x) = (x : Tangent G) :=
      congrArg Subtype.val (E.apply_symm_apply x)
    calc
      _ = LieGroups.lieAdjoint (I := Chart G) (realHom f p) (D (E.symm x)) := hDiff _
      _ = T x := by rw [hp, hx]; rfl
  have hA : A.det = Real.exp (∑ i, (α i).1 Y) := by
    rw [← LinearMap.det_conj A E, hconj]
    exact hdet
  let : IsAlgebraicGroup H.X.left S := {
    toIsAffineGroupScheme := { toGrpObj := H.grp, toIsAffineHom := isAffineHom_of_isAffine _ }
    toLocallyOfFiniteType := inferInstanceAs (LocallyOfFiniteType H.X.hom) }
  obtain ⟨m, r, hr⟩ := exists_closedImmersion_generalLinear (k := ℝ) H.X.left
  let i : H ⟶ GeneralLinear.groupScheme ℝ m := r
  let : IsClosedImmersion i.hom.hom.left := hr
  rw [unipotent_mulEquivHaarChar_eq_abs_det hU i mE c hc hci]
  change ENNReal.ofReal |A.det| = _
  rw [hA, abs_of_pos (Real.exp_pos _)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- Every Cartan exponential lifts through the inclusion of the
imaginary-parameter centralizer into a group containing that centralizer.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cartanExp_lift_of_imaginaryParameterCentralizer
    {K G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [LieAlgebra.IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) (hL : subgroupSchemePoints G L pt = imaginaryParameterGroupCentralizer a ν)
    (f : K ⟶ G) (s : (L : Grp (Over S)) ⟶ K) (hs : s ≫ f = L.arrow) (Y : a) :
    ∃ z : pt ⟶ (L : Grp (Over S)).X,
      realHom f (z ≫ s.hom.hom) = lieGroupExp (I := Chart G) (Y : Tangent G) := by
  obtain ⟨n, ρ₀, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := ρ₀
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  let g := lieGroupExp (I := Chart G) (Y : Tangent G)
  have hg : g ∈ imaginaryParameterGroupCentralizer a ν := by
    rw [imaginaryParameterGroupCentralizer, Subgroup.mem_centralizer_iff]
    rintro _ ⟨u, rfl⟩
    have hzero : ⁅(imaginaryParameterElement a ν : Tangent G), (Y : Tangent G)⁆ = 0 :=
      congrArg Subtype.val (trivial_lie_zero a a (imaginaryParameterElement a ν) Y)
    exact commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hρi _ _
      (by rw [smul_lie, hzero, smul_zero])
  rw [← hL] at hg
  obtain ⟨z, hz⟩ := (mem_subgroupSchemePoints_iff G L pt g).mp hg
  refine ⟨z, ?_⟩
  change (z ≫ s.hom.hom) ≫ f.hom.hom = g
  rw [Category.assoc, show s.hom.hom ≫ f.hom.hom = L.arrow.hom.hom from
    congrArg (fun e ↦ e.hom.hom) hs]
  exact hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Conjugation by the Levi point over a Cartan exponential scales Haar
measure on the specialization radical by the exponential of the sum
over the roots positive on the imaginary parameter.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_imaginaryParameterLevi_conjugation_haarChar
    {K G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) (hL : subgroupSchemePoints G L pt = imaginaryParameterGroupCentralizer a ν)
    (f : K ⟶ G) (s : (L : Grp (Over S)) ⟶ K) (hs : s ≫ f = L.arrow)
    (U : Subobject K) [IsAffine (U : Grp (Over S)).X.left]
    [Smooth (U : Grp (Over S)).X.hom] (hU : IsNormalSubgroupScheme K U)
    (hUn : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ
      (U : Grp (Over S)).X.left)
    [MeasurableSpace (pt ⟶ (U : Grp (Over S)).X)]
    [BorelSpace (pt ⟶ (U : Grp (Over S)).X)]
    [LocallyCompactSpace (pt ⟶ (U : Grp (Over S)).X)]
    [SecondCountableTopology (pt ⟶ (U : Grp (Over S)).X)]
    (mE : Measure (Model (U : Grp (Over S)))) [mE.IsAddHaarMeasure]
    [IsClosedImmersion (U.arrow ≫ f).hom.hom.left]
    (hV : (LieGroups.homLieDifferential (I := Chart (U : Grp (Over S)))
      (J := Chart G) (realHom (U.arrow ≫ f))).toLinearMap.range =
        ⨆ α : {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im},
          (rootSpace a α.1.1).toSubmodule)
    (Y : a) :
    let PositiveRoots := {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im}
    letI : Fintype PositiveRoots := Fintype.ofFinite _
    let H := (U : Grp (Over S))
    ∃ (z : pt ⟶ (L : Grp (Over S)).X) (c : (pt ⟶ H.X) ≃ₜ* (pt ⟶ H.X)),
      realHom f (z ≫ s.hom.hom) = lieGroupExp (I := Chart G) (Y : Tangent G) ∧
      ContMDiff (Chart H) (Chart H) ∞ c ∧
      (∀ x : pt ⟶ H.X, realHom U.arrow (c x) =
        MulAut.conj (z ≫ s.hom.hom) (realHom U.arrow x)) ∧
      (mulEquivHaarChar c : ℝ≥0∞) = ENNReal.ofReal
        (Real.exp (∑ α : PositiveRoots, α.1.1 Y)) := by
  obtain ⟨z, hz⟩ := exists_cartanExp_lift_of_imaginaryParameterCentralizer a ν L hL f s hs Y
  let PositiveRoots := {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im}
  let : Fintype PositiveRoots := Fintype.ofFinite _
  obtain ⟨c, hc, hcEq, hcHaar⟩ := exists_mulEquivHaarChar_conjugation_eq_exp_sum_roots a
    (Subtype.val : PositiveRoots → a.root) Subtype.val_injective Y U hU hUn mE f
    (z ≫ s.hom.hom) hz hV
  exact ⟨z, c, hz, hc, hcEq, hcHaar⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- At the point of the specialization subgroup lying over a Cartan
exponential in the imaginary-parameter Levi, the modular character is
the root-sum Haar factor times the modular character of the Levi.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_imaginaryParameterLevi_modularCharacter
    {K G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine K.X.left] [Smooth K.X.hom]
    [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) [IsAffine (L : Grp (Over S)).X.left]
    [Smooth (L : Grp (Over S)).X.hom]
    (hL : subgroupSchemePoints G L pt = imaginaryParameterGroupCentralizer a ν)
    (f : K ⟶ G) (s : (L : Grp (Over S)) ⟶ K) (hs : s ≫ f = L.arrow)
    (p : K ⟶ (L : Grp (Over S))) (r : K ⟶ K) (hps : p ≫ s = r) (hsp : s ≫ p = 𝟙 _)
    (U : Subobject K) (hU : U = equalizerSubobject r (0 : K ⟶ K))
    [IsAffine (U : Grp (Over S)).X.left] [Smooth (U : Grp (Over S)).X.hom]
    (hN : IsNormalSubgroupScheme K U)
    (hUn : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ
      (U : Grp (Over S)).X.left)
    [MeasurableSpace (pt ⟶ K.X)] [BorelSpace (pt ⟶ K.X)] [LocallyCompactSpace (pt ⟶ K.X)]
    [MeasurableSpace (pt ⟶ (L : Grp (Over S)).X)] [BorelSpace (pt ⟶ (L : Grp (Over S)).X)]
    [LocallyCompactSpace (pt ⟶ (L : Grp (Over S)).X)]
    [SecondCountableTopology (pt ⟶ (L : Grp (Over S)).X)]
    [MeasurableSpace (pt ⟶ (U : Grp (Over S)).X)] [BorelSpace (pt ⟶ (U : Grp (Over S)).X)]
    [LocallyCompactSpace (pt ⟶ (U : Grp (Over S)).X)]
    [SecondCountableTopology (pt ⟶ (U : Grp (Over S)).X)]
    (mE : Measure (Model (U : Grp (Over S)))) [mE.IsAddHaarMeasure]
    [IsClosedImmersion (U.arrow ≫ f).hom.hom.left]
    (hV : (LieGroups.homLieDifferential (I := Chart (U : Grp (Over S)))
      (J := Chart G) (realHom (U.arrow ≫ f))).toLinearMap.range =
        ⨆ α : {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im},
          (rootSpace a α.1.1).toSubmodule)
    (Y : a) :
    let PositiveRoots := {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im}
    letI : Fintype PositiveRoots := Fintype.ofFinite _
    ∃ z : pt ⟶ (L : Grp (Over S)).X,
      realHom f (realHom s z) = lieGroupExp (I := Chart G) (Y : Tangent G) ∧
      (Measure.modularCharacter (realHom s z) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (∑ α : PositiveRoots, α.1.1 Y)) *
          (Measure.modularCharacter z : ℝ≥0∞) := by
  subst U
  let U := equalizerSubobject r (0 : K ⟶ K)
  let H := (U : Grp (Over S))
  obtain ⟨e, he, _⟩ := exists_specializationKernel_realPointsHomeomorph r s p hps hsp
  let conjugation (z : pt ⟶ (L : Grp (Over S)).X) : (pt ⟶ H.X) ≃ₜ* (pt ⟶ H.X) :=
    Classical.choose (exists_smooth_conjugation_realPoints_of_normal U hN f (realHom s z))
  have hconj (z : pt ⟶ (L : Grp (Over S)).X) (x : pt ⟶ H.X) :
      realHom U.arrow (conjugation z x) = MulAut.conj (realHom s z) (realHom U.arrow x) :=
    (Classical.choose_spec
      (exists_smooth_conjugation_realPoints_of_normal U hN f (realHom s z))).2.2.1 x
  have hcomm (z : pt ⟶ (L : Grp (Over S)).X) (x : pt ⟶ H.X) :
      realHom s z * realHom U.arrow x =
        realHom U.arrow (conjugation z x) * realHom s z := by
    rw [hconj, MulAut.conj_apply, inv_mul_cancel_right]
  obtain ⟨z, c, hz, _, hc, hchar⟩ :=
    exists_imaginaryParameterLevi_conjugation_haarChar a ν L hL f s hs U hN hUn mE hV Y
  have hcEq : conjugation z = c := by
    apply DFunLike.ext
    intro x
    apply (subgroupSchemePoints_injective K U pt)
    exact (hconj z x).trans (hc x).symm
  refine ⟨z, hz, ?_⟩
  rw [modularCharacter_eq_haarChar_mul_of_split
    (realHom U.arrow) (realHom s) e he conjugation hcomm z, ENNReal.coe_mul, hcEq, hchar]

end RestrictedCartanHaar

end Langlands.RealCoveringGroups
