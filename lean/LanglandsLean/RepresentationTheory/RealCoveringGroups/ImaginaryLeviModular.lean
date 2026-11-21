import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterSpecialization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneTorusReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization

/-!
# The modular character of the imaginary-parameter Levi

The home entry is `unitary_shimura.cocharacter_conjugation`.
Central Cartan exponentials commute with an identity neighbourhood in
the Levi. The rank-one quarter rotations invert the selected coroot
exponentials. Together these facts give the parabolic half-sum factor.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme TauCeti
open Langlands.AlgebraicGeometry LieAlgebra LieModule
open MeasureTheory
open scoped NNReal ENNReal CategoryTheory.MonObj MonoidalCategory ContDiff Manifold Matrix.Norms.Operator
namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local instance leviMod_normalRestrictionOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance leviMod_normalRestrictionGrpObj (G : Grp (Over S)) :
    GrpObj (G.X.left.asOver S) := G.grp

local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance leviMod_normalTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance leviMod_normalSmooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)
local instance leviMod_normalCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance leviMod_normalLieGroup (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance leviMod_normalT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance leviMod_normalMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance leviMod_normalFiniteDimensional (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model Q))


local instance leviModTopologicalGroup (Q : Grp (Over S)) [IsAffine Q.X.left] :
    IsTopologicalGroup (pt ⟶ Q.X) := realPoints_isTopologicalGroup (G := Q.X.left)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The modular character of the imaginary-parameter Levi is one at a
lift of the exponential of a central Cartan vector.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem imaginaryParameterLevi_modularCharacter_eq_one_of_mem_centerCartan
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) [IsAffine (L : Grp (Over S)).X.left] [Smooth (L : Grp (Over S)).X.hom]
    [LocallyCompactSpace (pt ⟶ (L : Grp (Over S)).X)]
    [SecondCountableTopology (pt ⟶ (L : Grp (Over S)).X)]
    (hL : subgroupSchemePoints G L pt = imaginaryParameterGroupCentralizer a ν)
    (Z : a) (hZ : Z ∈ imaginaryLeviCenterCartan a ν) (z : pt ⟶ (L : Grp (Over S)).X)
    (hz : realGroupHom L.arrow z = lieGroupExp (I := Chart G) (Z : Tangent G)) :
    Measure.modularCharacter z = 1 := by
  let H := (L : Grp (Over S))
  let i := realGroupHom L.arrow
  have hi : Function.Injective i := subgroupSchemePoints_injective G L pt
  let f := L.arrow.hom.hom.left
  let : f.IsOver S := ⟨L.arrow.hom.hom.w⟩
  let : IsMonHom (f.asOver S) := by
    change IsMonHom L.arrow.hom.hom
    infer_instance
  have hs : ContMDiff (Chart H) (Chart G) ∞ i := contMDiff_realPointsMap H.X.left f
  let D := LieGroups.homLieDifferential (I := Chart H) (J := Chart G) i
  have hD (X : Tangent H) : D X ∈ imaginaryParameterCentralizer a ν := by
    have hle : i.range ≤ imaginaryParameterGroupCentralizer a ν := by
      rintro _ ⟨y, rfl⟩
      rw [← hL]
      exact (mem_subgroupSchemePoints_iff G L pt _).mpr ⟨y, rfl⟩
    have hx := LieGroups.subgroupTangentSet_mono (I := Chart G) hle
      (LieGroups.homLieDifferential_mem_subgroupTangentSet_range i hs X)
    rw [subgroupTangentSet_imaginaryParameterGroupCentralizer_realPoints G.X.left a ν] at hx
    exact hx
  obtain ⟨m, ρ₀, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin m) (Fin m) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := ρ₀
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  obtain ⟨E, hE0, hE1, hE⟩ := exists_lieGroupExp_localHomeomorph
    (I := Chart H) (G := pt ⟶ H.X)
  have h1 : (1 : pt ⟶ H.X) ∈ E.target := hE1 ▸ E.map_source hE0
  apply modularCharacter_eq_one_of_commutes_near_one z E.target E.open_target h1
  intro x hx
  have hxEq : lieGroupExp (I := Chart H) (E.symm x) = x :=
    (hE (E.map_target hx)).trans (E.right_inv hx)
  have hxi : i x = lieGroupExp (I := Chart G) (D (E.symm x)) :=
    (congrArg i hxEq.symm).trans (lieGroupExp_naturality i hs _)
  change z * x = x * z
  apply hi
  rw [map_mul, map_mul, hxi]
  rw [show i z = lieGroupExp (I := Chart G) (Z : Tangent G) from hz]
  exact (commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hρi _ _
    ((mem_imaginaryLeviCenterCartan_iff a ν Z).mp hZ _ (hD _))).eq


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The rank-one quarter rotation associated to a root of the
imaginary-parameter Levi belongs to that Levi and inverts its coroot
exponential line.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_corootExp_inversion_in_imaginaryParameterLevi
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) (hL : subgroupSchemePoints G L pt = imaginaryParameterGroupCentralizer a ν)
    (α : a.root) (hα : (ν (IsKilling.coroot α.1)).im = 0) :
    ∃ n : pt ⟶ (L : Grp (Over S)).X, ∀ (t : ℝ) (z : pt ⟶ (L : Grp (Over S)).X),
      realGroupHom L.arrow z = lieGroupExp (I := Chart G) (t • (IsKilling.coroot α.1 : Tangent G)) →
        MulAut.conj n z = z⁻¹ := by
  let H := imaginaryParameterElement a ν
  have hroot := a.isNonZero_coe_root α
  have hαH : α.1 H = 0 := (root_imaginaryParameterElement_eq_zero_iff a ν α.1 hroot).mpr hα
  obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hroot
  let φ := sl2HomOfTriple ht
  have hH : φ sl2H = (IsKilling.coroot α.1 : Tangent G) :=
    (sl2HomOfTriple_H ht).trans (ht.h_eq_coroot hroot he hf)
  let : IsAlgebraicGroup G.X.left S := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := isAffineHom_of_isAffine _ }
    toLocallyOfFiniteType := inferInstanceAs (LocallyOfFiniteType G.X.hom) }
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : T2Space (points ℝ G.X.left ℝ) := realPoints_t2Space G.X.left
  let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) := realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  obtain ⟨Φ, ⟨hΦ, hdΦ⟩, _⟩ :=
    existsUnique_rankOneHom_of_algebraicGroup G.X.left (I := Chart G) φ
  let n := Φ (sl2Rotation (Real.pi / 2))
  have he0 : ⁅(H : Tangent G), e⁆ = 0 := by
    change ⁅H, e⁆ = 0
    rw [IsKilling.lie_eq_smul_of_mem_rootSpace he H, hαH, zero_smul]
  have hf0 : ⁅(H : Tangent G), f⁆ = 0 := by
    change ⁅H, f⁆ = 0
    rw [IsKilling.lie_eq_smul_of_mem_rootSpace hf H]
    simp only [Pi.neg_apply, hαH, neg_zero, zero_smul]
  have hrot : n = lieGroupExp (I := Chart G) ((Real.pi / 2) • (e - f)) := by
    change Φ (sl2Rotation (Real.pi / 2)) = _
    rw [map_sl2Rotation_eq_lieGroupExp Φ hΦ, hdΦ, sl2TangentLieEquiv.apply_symm_apply]
    simp only [sl2CompactGenerator, map_sub, φ, sl2HomOfTriple_E, sl2HomOfTriple_F]
  obtain ⟨m, ρ₀, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin m) (Fin m) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := ρ₀
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  have hn : n ∈ subgroupSchemePoints G L pt := by
    rw [hL, imaginaryParameterGroupCentralizer, Subgroup.mem_centralizer_iff]
    rintro _ ⟨u, rfl⟩
    rw [hrot]
    exact commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hρi _ _
      (by rw [smul_lie, lie_smul, lie_sub, he0, hf0, sub_self, smul_zero, smul_zero])
  obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff G L pt n).mp hn
  refine ⟨q, ?_⟩
  intro t z hz
  let D := LieGroups.homLieDifferential (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := Chart G) Φ
  have hD : D (sl2TangentLieEquiv.symm sl2H) = (IsKilling.coroot α.1 : Tangent G) := by
    change (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) Φ 1 (sl2TangentLieEquiv.symm sl2H)) = _
    rw [hdΦ, sl2TangentLieEquiv.apply_symm_apply, hH]
  have hadj : LieGroups.lieAdjoint (I := Chart G) n (IsKilling.coroot α.1 : Tangent G) =
      -(IsKilling.coroot α.1 : Tangent G) := by
    have h := rankOne_quarter_lieAdjoint_diagonal Φ hΦ
    change LieGroups.lieAdjoint (I := Chart G) n (D (sl2TangentLieEquiv.symm sl2H)) =
      -D (sl2TangentLieEquiv.symm sl2H) at h
    rwa [hD] at h
  have hi : Function.Injective (realGroupHom L.arrow) := subgroupSchemePoints_injective G L pt
  apply hi
  change realGroupHom L.arrow (MulAut.conj q z) = realGroupHom L.arrow z⁻¹
  have hq' : realGroupHom L.arrow q = n := hq
  have hconj : realGroupHom L.arrow (MulAut.conj q z) =
      MulAut.conj n (realGroupHom L.arrow z) := by simp only [MulAut.conj_apply, map_mul, map_inv, hq']
  rw [hconj, map_inv, hz]
  change (MulAut.conj n).toMonoidHom
    (lieGroupExp (I := Chart G) (t • (IsKilling.coroot α.1 : Tangent G))) = _
  rw [lieGroupExp_naturality (MulAut.conj n).toMonoidHom
    (LieGroups.contMDiff_conjugation (I := Chart G) n)]
  change lieGroupExp (I := Chart G) (LieGroups.lieAdjoint (I := Chart G) n
    (t • (IsKilling.coroot α.1 : Tangent G))) = _
  rw [map_smul, hadj, smul_neg, lieGroupExp_neg]

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1550000 in
/-- The modular character of the imaginary-parameter Levi is trivial at
every point lying over an exponential of the original split Cartan.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem imaginaryParameterLevi_modularCharacter_eq_one_of_cartanExp
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) [IsAffine (L : Grp (Over S)).X.left] [Smooth (L : Grp (Over S)).X.hom]
    [LocallyCompactSpace (pt ⟶ (L : Grp (Over S)).X)]
    [SecondCountableTopology (pt ⟶ (L : Grp (Over S)).X)]
    (hL : subgroupSchemePoints G L pt = imaginaryParameterGroupCentralizer a ν)
    (Y : a) (z : pt ⟶ (L : Grp (Over S)).X)
    (hz : realGroupHom L.arrow z = lieGroupExp (I := Chart G) (Y : Tangent G)) :
    Measure.modularCharacter z = 1 := by
  let i := realGroupHom L.arrow
  have hi : Function.Injective i := subgroupSchemePoints_injective G L pt
  have hexists (X : a) : ∃ y : pt ⟶ (L : Grp (Over S)).X,
      i y = lieGroupExp (I := Chart G) (X : Tangent G) := by
    obtain ⟨y, hy⟩ := exists_cartanExp_lift_of_imaginaryParameterCentralizer a ν L hL
      (𝟙 G) L.arrow (Category.comp_id _) X
    change (y ≫ L.arrow.hom.hom) ≫ 𝟙 G.X = _ at hy
    refine ⟨y, ?_⟩
    change y ≫ L.arrow.hom.hom = _
    simpa only [Category.comp_id] using hy
  let lift (X : a) : pt ⟶ (L : Grp (Over S)).X := Classical.choose (hexists X)
  have hlift (X : a) : i (lift X) = lieGroupExp (I := Chart G) (X : Tangent G) :=
    Classical.choose_spec (hexists X)
  have hzero : lift 0 = 1 := by
    apply hi
    rw [hlift, map_one]
    exact lieGroupExp_zero
  obtain ⟨m, ρ₀, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin m) (Fin m) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := ρ₀
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  let d := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hexp (X : Tangent G) :
      (ρ (lieGroupExp (I := Chart G) X) : M) = NormedSpace.exp (d X) := by
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
    rfl
  have hadd (X W : a) : lift (X + W) = lift X * lift W := by
    apply hi
    rw [map_mul, hlift, hlift, hlift]
    apply (show Function.Injective ρ from hρi)
    rw [map_mul]
    apply Units.ext
    change (ρ (lieGroupExp (I := Chart G) ((X + W : a) : Tangent G)) : M) =
      (ρ (lieGroupExp (I := Chart G) (X : Tangent G)) : M) *
        (ρ (lieGroupExp (I := Chart G) (W : Tangent G)) : M)
    simp only [hexp]
    change NormedSpace.exp (d ((X : Tangent G) + (W : Tangent G))) = _
    have hcomm : Commute (d X) (d W) := by
      have hb : ⁅(X : Tangent G), (W : Tangent G)⁆ = 0 :=
        congrArg Subtype.val (trivial_lie_zero a a X W)
      apply sub_eq_zero.mp
      simpa only [d.map_lie, map_zero, Ring.lie_def] using congrArg d hb
    rw [map_add, NormedSpace.exp_add_of_commute hcomm]
  have hspan (X : a) (hX : X ∈ imaginaryLeviCorootSpan a ν) :
      ∀ t : ℝ, Measure.modularCharacter (lift (t • X)) = 1 := by
    unfold imaginaryLeviCorootSpan at hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨α, rfl⟩ := hX
      obtain ⟨n, hn⟩ := exists_corootExp_inversion_in_imaginaryParameterLevi a ν L hL α.1 α.2
      intro t
      exact modularCharacter_eq_one_of_conjugate_inv _ n (hn t _ (hlift _))
    | zero =>
      intro t
      rw [smul_zero, hzero, map_one]
    | add X W _ _ hX hW =>
      intro t
      rw [smul_add, hadd, map_mul, hX t, hW t, one_mul]
    | smul u X _ hX =>
      intro t
      rw [smul_smul]
      exact hX (t * u)
  have hcompl := isCompl_imaginaryLeviCorootSpan_imaginaryLeviCenterCartan a ν
  have hmem : Y ∈ imaginaryLeviCorootSpan a ν ⊔ imaginaryLeviCenterCartan a ν := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨X, hX, W, hW, hsum⟩ := Submodule.mem_sup.mp hmem
  have hz' : z = lift Y := hi (hz.trans (hlift Y).symm)
  rw [hz', ← hsum, hadd, map_mul]
  have hX₁ := hspan X hX 1
  rw [one_smul] at hX₁
  rw [hX₁, one_mul]
  exact imaginaryParameterLevi_modularCharacter_eq_one_of_mem_centerCartan a ν L hL W hW
    (lift W) (hlift W)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- On Cartan exponentials, the modular character of the filtration group
is the exponential of the sum of the selected roots. Its positive square
root is the exponential of their half-sum.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_imaginaryParameterLevi_modularCharacter_eq_exp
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
      (J := Chart G) (realGroupHom (U.arrow ≫ f))).toLinearMap.range =
        ⨆ α : {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im},
          (rootSpace a α.1.1).toSubmodule)
    (Y : a) :
    let PositiveRoots := {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im}
    letI : Fintype PositiveRoots := Fintype.ofFinite _
    ∃ z : pt ⟶ (L : Grp (Over S)).X,
      realGroupHom f (realGroupHom s z) = lieGroupExp (I := Chart G) (Y : Tangent G) ∧
      (Measure.modularCharacter (realGroupHom s z) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (∑ α : PositiveRoots, α.1.1 Y)) ∧
      Real.sqrt (Measure.modularCharacter (realGroupHom s z) : ℝ) =
        Real.exp ((∑ α : PositiveRoots, α.1.1 Y) / 2) := by
  obtain ⟨z, hz, hmod⟩ :=
    exists_imaginaryParameterLevi_modularCharacter a ν L hL f s hs p r hps hsp U hU hN hUn mE hV Y
  have hzL : realGroupHom L.arrow z = lieGroupExp (I := Chart G) (Y : Tangent G) := by
    have hcomp : s.hom.hom ≫ f.hom.hom = L.arrow.hom.hom :=
      congrArg (fun j ↦ j.hom.hom) hs
    change (z ≫ s.hom.hom) ≫ f.hom.hom = _ at hz
    rwa [Category.assoc, hcomp] at hz
  have hmodL := imaginaryParameterLevi_modularCharacter_eq_one_of_cartanExp a ν L hL Y z hzL
  rw [hmodL, ENNReal.coe_one, mul_one] at hmod
  refine ⟨z, hz, hmod, ?_⟩
  have hreal := congrArg ENNReal.toReal hmod
  simp only [ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  rw [hreal]
  suffices h : ∀ x : ℝ, Real.sqrt (Real.exp x) = Real.exp (x / 2) from h _
  intro x
  have he : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, Real.sqrt_mul_self (Real.exp_nonneg _)]



end Langlands.RealCoveringGroups
