import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationAlgebraPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialPower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GlobalCoordinateHaar
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# Exponential coordinates of real unipotent groups

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Dpt" => specOver ℝ (DualNumber ℝ)
local notation "Line" => specOver ℝ (Polynomial ℝ)
local notation "Mat" n:arg => Matrix (Fin n) (Fin n) ℝ

local instance expCoordOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance expCoordGrpObj (Q : Grp (Over S)) : GrpObj (Q.X.left.asOver S) := Q.grp
local instance expCoordComplete (n : ℕ) : CompleteSpace (Mat n) := FiniteDimensional.complete ℝ _

private def evalRealPower (t : ℝ) : Polynomial ℝ →ₐ[ℝ] ℝ := Polynomial.aeval t
private def evalRealInfinitesimal : Polynomial ℝ →ₐ[ℝ] DualNumber ℝ :=
  Polynomial.aeval DualNumber.eps

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Evaluation at one of a polynomial power curve gives the normed
matrix exponential of its infinitesimal matrix.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem generalLinear_realPoint_powerCurve_eq_exp
    {G : Grp (Over S)} [IsAffine G.X.left] {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    (x : pt ⟶ G.X) (u : Line ⟶ G.X)
    (hu : ∀ q : ℕ, specOverHom ℝ (evalRealPower (q : ℝ)) ≫ u = x ^ q)
    (L : Mat n)
    (hL : ∀ i j, ((generalLinearPointHom G.X.left n (DualNumber ℝ) f
        (specOverHom ℝ evalRealInfinitesimal ≫ u)) i j).snd = L i j) :
    (generalLinearRealPointHom G.X.left n f x : Mat n) = NormedSpace.exp L := by
  obtain ⟨d, hd, he⟩ := exists_polynomialPowerCurve_matrixExp f ℝ x u hu L hL
  have hExp : NormedSpace.exp L = ∑ j ∈ Finset.range d, ((j.factorial : ℝ)⁻¹) • L ^ j := by
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) L
    have ht : HasSum (fun j : ℕ ↦ ((j.factorial : ℝ)⁻¹) • L ^ j)
        (∑ j ∈ Finset.range d, ((j.factorial : ℝ)⁻¹) • L ^ j) := by
      apply hasSum_sum_of_ne_finset_zero
      intro j hj
      rw [pow_eq_zero_of_le (by simpa using hj) hd, smul_zero]
    exact hs.unique ht
  let e := evalRealPower 1
  have hx : specOverHom ℝ e ≫ u = x := by
    simpa only [Nat.cast_one, pow_one] using hu 1
  have hmap := GeneralLinear.schemePointsMulEquiv_mapValue n (Polynomial ℝ) e (u ≫ f.hom.hom)
  change GeneralLinear.schemePointsMulEquiv n ℝ (specOverHom ℝ e ≫ (u ≫ f.hom.hom)) = _ at hmap
  rw [← Category.assoc, hx] at hmap
  rw [hExp]
  apply Matrix.ext
  intro i j
  have heval := congrArg (fun A : Matrix.GeneralLinearGroup (Fin n) ℝ ↦ A.val i j) hmap
  change generalLinearRealPointHom G.X.left n f x i j =
    e (generalLinearPointHom G.X.left n (Polynomial ℝ) f u i j) at heval
  rw [heval, he]
  simp [e, evalRealPower, Matrix.sum_apply]

local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance expCoordTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance expCoordSmooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)
local instance expCoordCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance expCoordLieGroup (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance expCoordT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance expCoordMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance expCoordAlgebraicGroup (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    IsAlgebraicGroup Q.X.left S := {
  toIsAffineGroupScheme := { toGrpObj := Q.grp, toIsAffineHom := isAffineHom_of_isAffine _ }
  toLocallyOfFiniteType := inferInstanceAs (LocallyOfFiniteType Q.X.hom) }

private theorem realMatrix_pow_size_eq_zero {n : ℕ} {L : Mat n} (hL : IsNilpotent L) :
    L ^ n = 0 := by
  have h := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hL).eq_zero
  rw [sub_eq_zero, Fintype.card_fin] at h
  simpa only [h, map_pow, Polynomial.aeval_X] using L.aeval_self_charpoly

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The real Lie exponential of a smooth unipotent algebraic group has
a smooth two-sided inverse obtained from the finite matrix logarithm.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_smooth_logarithm_of_unipotent
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (hG : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ G.X.left)
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left] :
    ∃ log : (pt ⟶ G.X) → Model G,
      ContMDiff (Chart G) 𝓘(ℝ, Model G) ∞ log ∧
      Function.LeftInverse log (lieGroupExp (I := Chart G)) ∧
      Function.RightInverse log (lieGroupExp (I := Chart G)) := by
  let ρ : (pt ⟶ G.X) →* (Mat n)ˣ := generalLinearRealPointHom G.X.left n f
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, Mat n) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
      (continuous_generalLinearRealPointHom G.X.left n f)
  let D := (LieGroups.unitsLieAlgebraEquiv (A := Mat n)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hρi : Function.Injective ρ := injective_generalLinearRealPointHom G.X.left n f
  let : Finite ρ.ker := by rw [ρ.ker_eq_bot_iff.mpr hρi]; infer_instance
  have hDi : Function.Injective D :=
    (LieGroups.unitsLieAlgebraEquiv (A := Mat n)).injective.comp (injective_mfderiv_of_finite_ker ρ hρ)
  have hExp (v : Tangent G) : (ρ (lieGroupExp (I := Chart G) v) : Mat n) =
      NormedSpace.exp (D v) := by
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
    rfl
  have hD (v : Tangent G) :
      D v = (generalLinearPointHom G.X.left n (DualNumber ℝ) f
        (realPointTangent G.X.left (1 : pt ⟶ G.X) v).val).val.map TrivSqZeroExt.snd :=
    generalLinear_differential_eq_dualNumber_snd G.X.left f hρ v
  have hsurj (x : pt ⟶ G.X) : ∃ v : Tangent G, lieGroupExp (I := Chart G) v = x ∧
      D v = unipotentMatrixLog n ((ρ x : Mat n) - 1) := by
    have hn : ((ρ x : Mat n) - 1) ^ n = 0 :=
      realMatrix_pow_size_eq_zero (isNilpotent_generalLinear_matrix_sub_one_of_unipotent G.X.left hG f ℝ x)
    obtain ⟨u, hu, hbase, hlog⟩ := exists_polynomialPowers_of_unipotentPoint_with_logarithm f ℝ x n hn
    let y : Dpt ⟶ G.X := specOverHom ℝ evalRealInfinitesimal ≫ u
    have hy : points.map ℝ G.X.left (TrivSqZeroExt.fstHom ℝ ℝ ℝ) y = 1 := hbase
    obtain ⟨v, hv⟩ := surjective_realPointTangent_one G.X.left ⟨y, hy⟩
    have hv' : (realPointTangent G.X.left (1 : pt ⟶ G.X) v).val = y := congrArg Subtype.val hv
    have hlogD : D v = unipotentMatrixLog n ((ρ x : Mat n) - 1) := by
      rw [hD, hv']
      apply Matrix.ext
      intro i j
      exact congrArg TrivSqZeroExt.snd (hlog i j)
    refine ⟨v, ?_, hlogD⟩
    apply hρi
    apply Units.ext
    rw [hExp]
    symm
    apply generalLinear_realPoint_powerCurve_eq_exp f x u hu (D v)
    intro i j
    rw [hlogD]
    exact congrArg TrivSqZeroExt.snd (hlog i j)
  have hinj : Function.Injective (lieGroupExp (I := Chart G) (G := pt ⟶ G.X)) := by
    intro v w h
    have hcurves (v : Tangent G) :
        ∃ u : Line ⟶ G.X, (∀ q : ℕ, specOverHom ℝ (evalRealPower (q : ℝ)) ≫ u =
          lieGroupExp (I := Chart G) v ^ q) ∧ specOverHom ℝ evalRealInfinitesimal ≫ u =
          (realPointTangent G.X.left (1 : pt ⟶ G.X) v).val := by
      let y := (realPointTangent G.X.left (1 : pt ⟶ G.X) v).val
      have hnil : IsNilpotent (D v) := by
        rw [hD]
        exact isNilpotent_generalLinear_dualNumber_matrix_snd_of_unipotent G.X.left hG f y
      obtain ⟨d, hd⟩ := hnil
      have hmat (i j : Fin n) : (generalLinearPointHom G.X.left n (DualNumber ℝ) f y) i j =
          ⟨(1 : Mat n) i j, D v i j⟩ := by
        apply TrivSqZeroExt.ext
        · let a := TrivSqZeroExt.fstHom ℝ ℝ ℝ
          have h := GeneralLinear.schemePointsMulEquiv_mapValue n (DualNumber ℝ) a (y ≫ f.hom.hom)
          change GeneralLinear.schemePointsMulEquiv n ℝ (specOverHom ℝ a ≫ (y ≫ f.hom.hom)) = _ at h
          rw [← Category.assoc, show specOverHom ℝ a ≫ y = 1 from
            (realPointTangent G.X.left (1 : pt ⟶ G.X) v).property] at h
          have he := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) ℝ ↦ M.val i j) h
          change (generalLinearPointHom G.X.left n ℝ f 1) i j =
            ((generalLinearPointHom G.X.left n (DualNumber ℝ) f y) i j).fst at he
          rw [map_one, Units.val_one] at he
          exact he.symm
        · exact (congrArg (fun M : Mat n ↦ M i j) (hD v)).symm
      obtain ⟨z, ⟨u, hu, h₁⟩, _⟩ := existsUnique_point_of_nilpotentTangent f ℝ y (D v) d
        (pow_eq_zero_of_le (Nat.le_succ d) hd) hmat
      have hz : z = lieGroupExp (I := Chart G) v := by
        apply hρi
        apply Units.ext
        rw [hExp]
        apply generalLinear_realPoint_powerCurve_eq_exp f z u hu (D v)
        intro i j
        have hε : specOverHom ℝ evalRealInfinitesimal ≫ u = y := h₁
        rw [hε]
        exact congrArg TrivSqZeroExt.snd (hmat i j)
      exact ⟨u, fun q ↦ (hu q).trans (congrArg (fun z ↦ z ^ q) hz), h₁⟩
    obtain ⟨u, hu, hεu⟩ := hcurves v
    obtain ⟨z, hz, hεz⟩ := hcurves w
    have he : u = z := affinePolynomialCurve_ext_of_natPoints (fun q ↦
      (hu q).trans ((congrArg (fun x ↦ x ^ q) h).trans (hz q).symm))
    apply injective_realPointTangent_one G.X.left
    apply Subtype.ext
    exact hεu.symm.trans ((congrArg (fun u ↦ specOverHom ℝ evalRealInfinitesimal ≫ u) he).trans hεz)
  let D₀ : Model G →ₗ[ℝ] Mat n := D.toLinearMap
  obtain ⟨P, hP⟩ := D₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hDi)
  let log (x : pt ⟶ G.X) : Model G := P (unipotentMatrixLog n ((ρ x : Mat n) - 1))
  have hlog (x : pt ⟶ G.X) : lieGroupExp (I := Chart G) (log x) = x := by
    obtain ⟨v, hv, hvD⟩ := hsurj x
    have he : log x = v := by
      change P (unipotentMatrixLog n ((ρ x : Mat n) - 1)) = v
      rw [← hvD]
      exact LinearMap.congr_fun hP v
    rw [he]
    exact hv
  refine ⟨log, ?_, fun v ↦ hinj (hlog (lieGroupExp (I := Chart G) v)), hlog⟩
  have hval : ContMDiff (Chart G) 𝓘(ℝ, Mat n) ∞ (fun x : pt ⟶ G.X ↦ (ρ x : Mat n)) :=
    Units.contMDiff_val.comp hρ
  have hpoly : ContDiff ℝ ∞ (fun A : Mat n ↦ unipotentMatrixLog n (A - 1)) := by
    unfold unipotentMatrixLog
    fun_prop
  exact (P.toContinuousLinearMap.contDiff.contMDiff.comp (hpoly.contMDiff.comp hval))

set_option backward.isDefEq.respectTransparency false in
/-- The real points of a smooth affine unipotent group are simply connected.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem simplyConnectedSpace_realPoints_of_unipotent
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (hG : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ G.X.left) :
    SimplyConnectedSpace (pt ⟶ G.X) := by
  obtain ⟨n, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let : IsClosedImmersion f.hom.hom.left := hf
  obtain ⟨log, hlog, hleft, hright⟩ := exists_smooth_logarithm_of_unipotent hG f
  let e : Model G ≃ₜ (pt ⟶ G.X) :=
    { toFun := lieGroupExp (I := Chart G)
      invFun := log
      left_inv := hleft
      right_inv := hright
      continuous_toFun := contMDiff_lieGroupExp.continuous
      continuous_invFun := hlog.continuous }
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

open MeasureTheory
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- On the original real points of a smooth unipotent algebraic group,
a smooth group automorphism scales a left Haar measure on image sets
by the absolute determinant of its Lie differential.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_haar_unipotent_automorphism_scaling
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (hG : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ G.X.left)
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    [MeasurableSpace (pt ⟶ G.X)] [BorelSpace (pt ⟶ G.X)]
    (mE : Measure (Model G)) [mE.IsAddHaarMeasure] :
    ∃ ν : Measure (pt ⟶ G.X), ν.IsHaarMeasure ∧
      ∀ (a : (pt ⟶ G.X) ≃* (pt ⟶ G.X))
        (_ : ContMDiff (Chart G) (Chart G) ∞ a)
        (_ : ContMDiff (Chart G) (Chart G) ∞ a.symm)
        (s : Set (pt ⟶ G.X)), MeasurableSet s →
          ν (a '' s) = ENNReal.ofReal
            |(LieGroups.homLieDifferential (I := Chart G) (J := Chart G) a.toMonoidHom).det| * ν s := by
  obtain ⟨log, hs, hleft, hright⟩ := exists_smooth_logarithm_of_unipotent hG f
  let : IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)
  let exp : Model G → (pt ⟶ G.X) := fun x ↦ lieGroupExp (I := Chart G) x
  have hExp : ContMDiff 𝓘(ℝ, Model G) (Chart G) ∞ exp := contMDiff_lieGroupExp
  let e : Model G ≃ₜ (pt ⟶ G.X) :=
    ⟨⟨exp, log, hleft, hright⟩, hExp.continuous, hs.continuous⟩
  have he : e 0 = 1 := lieGroupExp_zero
  have hfst : ContDiff ℝ ∞ (Prod.fst : Model G × Model G → Model G) := contDiff_fst
  have hsnd : ContDiff ℝ ∞ (Prod.snd : Model G × Model G → Model G) := contDiff_snd
  have hmul : ContDiff ℝ ∞ (fun p : Model G × Model G ↦ e.symm (e p.1 * e p.2)) :=
    (hs.comp ((hExp.comp hfst.contMDiff).mul (hExp.comp hsnd.contMDiff))).contDiff
  obtain ⟨ν, hν, hscale⟩ := exists_haar_with_linearized_automorphism_scaling mE e he hmul
  refine ⟨ν, hν, ?_⟩
  intro a ha hi s hmeas
  let T : Model G ≃L[ℝ] Model G := LieGroups.equivLieDifferential (I := Chart G) (J := Chart G) a ha hi
  have hT (x : Model G) : a (e x) = e (T x) :=
    lieGroupExp_naturality a.toMonoidHom ha x
  exact hscale a T hT s hmeas

set_option backward.isDefEq.respectTransparency false in
private theorem mulEquivHaarChar_eq_of_image_scaling
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.Regular] (a : H ≃ₜ* H) (c : ℝ≥0∞)
    (h : ∀ s : Set H, MeasurableSet s → ν (a '' s) = c * ν s) :
    (mulEquivHaarChar a : ℝ≥0∞) = c := by
  obtain ⟨K, hK, hKm⟩ := exists_compact_mem_nhds (1 : H)
  have hp : ν K ≠ 0 := (Measure.measure_pos_of_mem_nhds ν hKm).ne'
  have hfin : ν K ≠ (⊤ : ℝ≥0∞) := hK.measure_lt_top.ne
  have he := mulEquivHaarChar_smul_preimage ν (X := a '' K) a
  rw [Set.preimage_image_eq _ a.injective, h K hK.isClosed.measurableSet] at he
  exact (ENNReal.mul_left_inj hp hfin).mp he

section HaarCharacter

local instance expCoordTopologicalGroup (Q : Grp (Over S)) [IsAffine Q.X.left] :
    IsTopologicalGroup (pt ⟶ Q.X) := realPoints_isTopologicalGroup (G := Q.X.left)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The Haar character of a smooth automorphism of the original real points
of a unipotent algebraic group is the absolute determinant of its real Lie
differential.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem unipotent_mulEquivHaarChar_eq_abs_det
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (hG : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ G.X.left)
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    [MeasurableSpace (pt ⟶ G.X)] [BorelSpace (pt ⟶ G.X)]
    [LocallyCompactSpace (pt ⟶ G.X)] [SecondCountableTopology (pt ⟶ G.X)]
    (mE : Measure (Model G)) [mE.IsAddHaarMeasure]
    (a : (pt ⟶ G.X) ≃ₜ* (pt ⟶ G.X))
    (ha : ContMDiff (Chart G) (Chart G) ∞ a)
    (hi : ContMDiff (Chart G) (Chart G) ∞ a.symm) :
    (mulEquivHaarChar a : ℝ≥0∞) = ENNReal.ofReal
      |(LieGroups.homLieDifferential (I := Chart G) (J := Chart G) a.toMulEquiv.toMonoidHom).det| := by
  obtain ⟨ν, hν, hs⟩ := exists_haar_unipotent_automorphism_scaling hG f mE
  let : ν.IsHaarMeasure := hν
  let : ν.Regular := inferInstance
  exact mulEquivHaarChar_eq_of_image_scaling ν a _ (hs a.toMulEquiv ha hi)

end HaarCharacter
end Langlands.RealCoveringGroups
