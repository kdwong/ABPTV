import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviModular
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicNormalizationDeterminant
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicRootSumTrace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra

/-! # The differential of the original half-modular character on the split Cartan -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme TauCeti
open Langlands.AlgebraicGeometry LieAlgebra LieModule
open MeasureTheory
open scoped NNReal ENNReal CategoryTheory.MonObj MonoidalCategory ContDiff Manifold Matrix.Norms.Operator
namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local instance parabolicModDiff_normalRestrictionOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance parabolicModDiff_normalRestrictionGrpObj (G : Grp (Over S)) :
    GrpObj (G.X.left.asOver S) := G.grp

local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance parabolicModDiff_normalTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance parabolicModDiff_normalSmooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)
local instance parabolicModDiff_normalCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance parabolicModDiff_normalLieGroup (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance parabolicModDiff_normalT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance parabolicModDiff_normalMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance parabolicModDiff_normalFiniteDimensional (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model Q))


local instance parabolicModDiffTopologicalGroup (Q : Grp (Over S)) [IsAffine Q.X.left] :
    IsTopologicalGroup (pt ⟶ Q.X) := realPoints_isTopologicalGroup (G := Q.X.left)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1550000 in
/-- The differential of the actual half-modular character on a tangent
vector mapping into the split Cartan is half the complementary root sum.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem originalParabolic_halfModularDifferential_on_cartan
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
    [SecondCountableTopology (pt ⟶ K.X)]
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
    (hf : Function.Injective (realGroupHom f)) (X : Tangent K)
    (hX : LieGroups.homLieDifferential (I := Chart K) (J := Chart G) (realGroupHom f) X ∈ a) :
    let PositiveRoots := {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im}
    let : Fintype PositiveRoots := Fintype.ofFinite _
    2 * (scalarCharacterLieDifferential (halfModularCharacter : (pt ⟶ K.X) →* ℂˣ)
      (contMDiff_halfModularCharacter (I := Chart K)) X).re =
        ∑ α : PositiveRoots, α.1.1 ⟨_, hX⟩ := by
  intro PositiveRoots
  let : Fintype PositiveRoots := Fintype.ofFinite _
  let Y : a := ⟨LieGroups.homLieDifferential (I := Chart K) (J := Chart G) (realGroupHom f) X, hX⟩
  let g := f.hom.hom.left
  let : g.IsOver S := ⟨f.hom.hom.w⟩
  let : IsMonHom (g.asOver S) := by
    change IsMonHom f.hom.hom
    infer_instance
  have hfs : ContMDiff (Chart K) (Chart G) ∞ (realGroupHom f) :=
    contMDiff_realPointsMap K.X.left g
  obtain ⟨z, hz, hmod, _⟩ :=
    exists_imaginaryParameterLevi_modularCharacter_eq_exp a ν L hL f s hs p r hps hsp
      U hU hN hUn mE hV Y
  have hexp : realGroupHom f (lieGroupExp (I := Chart K) X) =
      lieGroupExp (I := Chart G) (Y : Tangent G) :=
    lieGroupExp_naturality (realGroupHom f) hfs X
  have hLift : lieGroupExp (I := Chart K) X = realGroupHom s z := hf (hexp.trans hz.symm)
  have hb : (Measure.modularCharacter (lieGroupExp (I := Chart K) X) : ℝ) =
      Real.exp (∑ α : PositiveRoots, α.1.1 Y) := by
    have h := congrArg ENNReal.toReal hmod
    rw [hLift]
    simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h
  exact two_re_halfModularCharacter_differential_eq_of_modular_exp (IP := Chart K) X _ hb

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1550000 in
/-- The infinitesimal half-modular normalization for the original real
parabolic equals its adjoint trace when the specialization has the specified
Levi and radical differential images.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem originalParabolic_two_re_halfModularDifferential_eq_trace_ad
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
    [SecondCountableTopology (pt ⟶ K.X)]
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
    (hf : Function.Injective (realGroupHom f))
    (hLc : L = algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)))
    (X : Tangent K) :
    2 * (scalarCharacterLieDifferential (halfModularCharacter : (pt ⟶ K.X) →* ℂˣ)
      (contMDiff_halfModularCharacter (I := Chart K)) X).re =
      LinearMap.trace ℝ (Tangent K) (LieAlgebra.ad ℝ (Tangent K) X) := by
  classical
  let g := f.hom.hom.left
  let : g.IsOver S := ⟨f.hom.hom.w⟩
  let : IsMonHom (g.asOver S) := by
    change IsMonHom f.hom.hom
    infer_instance
  have hfs : ContMDiff (Chart K) (Chart G) ∞ (realGroupHom f) :=
    contMDiff_realPointsMap K.X.left g
  let F := LieGroups.homLieHom (I := Chart K) (J := Chart G) (realGroupHom f) hfs
  let : Finite (realGroupHom f).ker := by
    rw [(realGroupHom f).ker_eq_bot hf]
    infer_instance
  have hF : Function.Injective F :=
    injective_mfderiv_of_finite_ker (realGroupHom f) hfs
  let Z := {α : a.root // (ν (IsKilling.coroot α.1)).im = 0}
  let Q := {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im}
  let R : Set a.root := {α | 0 ≤ (ν (IsKilling.coroot α.1)).im}
  let V (α : a.root) := (rootSpace a α.1).toSubmodule
  have hspan : F.toLinearMap.range =
      (a.toSubmodule ⊔ ⨆ α : Z, V α.1) ⊔ ⨆ α : Q, V α.1 := by
    have h := specialization_realDifferential_range_eq_sup f p s hsp U (by simpa only [hps] using hU)
    rw [hs, hV,
      algebraicCentralizer_realDifferential_range_eq_imaginaryParameterCentralizer a ν L hLc hL,
      imaginaryParameterCentralizer_toSubmodule, sup_comm] at h
    exact h
  have hroot : F.toLinearMap.range = a.toSubmodule ⊔ ⨆ α : R, V α.1 := by
    rw [hspan, sup_assoc]
    congr 1
    apply le_antisymm
    · refine sup_le (iSup_le fun α ↦ ?_) (iSup_le fun α ↦ ?_)
      · exact le_iSup (fun β : R ↦ V β.1) ⟨α.1, le_of_eq α.property.symm⟩
      · exact le_iSup (fun β : R ↦ V β.1) ⟨α.1, le_of_lt α.property⟩
    · refine iSup_le fun α ↦ ?_
      have hα : 0 ≤ (ν (IsKilling.coroot α.1.1)).im := α.property
      rcases eq_or_lt_of_le hα with h | h
      · exact (le_iSup (fun β : Z ↦ V β.1) ⟨α.1, h.symm⟩).trans le_sup_left
      · exact (le_iSup (fun β : Q ↦ V β.1) ⟨α.1, h⟩).trans le_sup_right
  let d := scalarCharacterLieDifferential (halfModularCharacter : (pt ⟶ K.X) →* ℂˣ)
    (contMDiff_halfModularCharacter (I := Chart K))
  let D : Tangent K →ₗ[ℝ] ℝ := (2 : ℝ) • Complex.reLm.comp d.toLinearMap
  have hD (Y W : Tangent K) : D ⁅Y, W⁆ = 0 := by
    change 2 * (d ⁅Y, W⁆).re = 0
    rw [d.map_lie, Ring.lie_def, mul_comm (d Y), sub_self, Complex.zero_re, mul_zero]
  have hCartan (Y : Tangent K) (hY : F Y ∈ a) :
      D Y = LinearMap.trace ℝ (Tangent K) (LieAlgebra.ad ℝ (Tangent K) Y) := by
    change 2 * (d Y).re = _
    rw [trace_ad_eq_positive_imaginary_root_sum a ν F hF hspan Y hY]
    exact originalParabolic_halfModularDifferential_on_cartan a ν L hL f s hs p r hps hsp
      U hU hN hUn mE hV hf Y hY
  exact realLieCharacter_eq_trace_ad_of_cartan_root_span F hF a (fun α : R ↦ V α.1)
    (fun α ↦ Weight.toLinear ℝ a (Tangent G) α.1.1)
    (fun α h ↦ a.isNonZero_coe_root α.1 (funext fun H ↦ LinearMap.congr_fun h H))
    (fun α H y hy ↦ IsKilling.lie_eq_smul_of_mem_rootSpace hy H) hroot D hD hCartan X

end Langlands.RealCoveringGroups
