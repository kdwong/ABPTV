import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusLogarithm

/-!
# The original positive split Cartan under a covering

The original torus exponential lifts through the inverse of the actual
covering differential. Uniqueness of covering lifts proves its group law.
The exponential identity identifies the lifted positive factor in the
original torus coordinates, including every central direction.

`Multiplicative` writes the additive torus coordinates as a group.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "V" T:arg => (Fin (realPointsDimension (Over.left (Grp.X T))) → ℝ)
local notation "Chart" T:arg => 𝓘(ℝ, V T)

local instance positiveCoverOver (T : Grp (Over S)) : T.X.left.Over S := ⟨T.X.hom⟩
local instance positiveCoverGrpObj (T : Grp (Over S)) :
    GrpObj (T.X.left.asOver S) := T.grp
local instance positiveCoverTopology (T : Grp (Over S)) :
    TopologicalSpace (pt ⟶ T.X) := realPointsTopology T.X.left
local instance positiveCoverTopologicalGroup (T : Grp (Over S)) [IsAffine T.X.left] :
    IsTopologicalGroup (pt ⟶ T.X) := realPoints_isTopologicalGroup (G := T.X.left)
local instance positiveCoverCharts (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : ChartedSpace (V T) (pt ⟶ T.X) :=
  realPointsChartedSpace T.X.left
local instance positiveCoverLieGroup (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ S)] : LieGroup (Chart T) ∞ (pt ⟶ T.X) :=
  realPoints_lieGroup T.X.left
local instance positiveCoverT2 (T : Grp (Over S)) [IsAffine T.X.left] :
    T2Space (pt ⟶ T.X) := realPoints_t2Space T.X.left
local instance positiveCoverRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable (T : Grp (Over S)) (hT : IsSplitTorus ℝ T)
  [IsAffine T.X.left] [Smooth (T.X.left ↘ S)]

local notation "𝔱" => GroupLieAlgebra (Chart T) (pt ⟶ T.X)

include hT

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
private theorem positive_torus_exp_add (X Y : 𝔱) :
    lieGroupExp (I := Chart T) (X + Y) = lieGroupExp X * lieGroupExp Y := by
  let : CommGroup (pt ⟶ T.X) :=
    { (inferInstance : Group (pt ⟶ T.X)) with mul_comm := realPoints_mul_comm T hT }
  let c (t : ℝ) := lieGroupExp (I := Chart T) (t • X) * lieGroupExp (t • Y)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (Chart T) ∞ c :=
    (contMDiff_lieGroupExp_smul X).mul (contMDiff_lieGroupExp_smul Y)
  have hc0 : c 0 = 1 := by simp only [c, zero_smul, lieGroupExp_zero, one_mul]
  have hadd (s t : ℝ) : c (s + t) = c s * c t := by
    simp only [c, lieGroupExp_smul_add, mul_mul_mul_comm]
  have hd : mfderiv 𝓘(ℝ, ℝ) (Chart T) c 0 (1 : ℝ) = X + Y := by
    rw [mfderiv_mul_at_zero_apply (contMDiff_lieGroupExp_smul X)
      (contMDiff_lieGroupExp_smul Y) (by simp [lieGroupExp_zero])
      (by simp [lieGroupExp_zero]), mfderiv_lieGroupExp_smul_zero,
      mfderiv_lieGroupExp_smul_zero]
  have h := oneParameter_eq_lieGroupExp hc hc0 hadd 1
  rw [hd, one_smul] at h
  simpa only [c, one_smul] using h.symm

variable {Ehat Hhat E H Ghat G : Type*}
  [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
  [FiniteDimensional ℝ Ehat] [TopologicalSpace Hhat]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (Ihat : ModelWithCorners ℝ Ehat Hhat) (I : ModelWithCorners ℝ E H)
  [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat] [LieGroup Ihat ∞ Ghat]
  [BoundarylessManifold Ihat Ghat] [T2Space Ghat]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The original positive torus exponential has a unique continuous lift.
It is a smooth injective homomorphism, and its exponential formula uses
the inverse of the actual covering differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_lifted_splitTorus_exponential
    (q : Ghat →* G) (hq : IsCoveringMap (q : Ghat → G))
    (hd : IsLocalDiffeomorph Ihat I ∞ q)
    (j : (pt ⟶ T.X) →* G) (hj : Function.Injective j)
    (hjs : ContMDiff (Chart T) I ∞ j) :
    let c := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
    ∃ (r : GroupLieAlgebra Ihat Ghat ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (a : Multiplicative (V T) →* Ghat),
      (∀ X, r X = LieGroups.homLieDifferential (I := Ihat) (J := I) q X) ∧
      ContMDiff 𝓘(ℝ, V T) Ihat ∞ (fun X ↦ a (Multiplicative.ofAdd X)) ∧
      Function.Injective a ∧
      (∀ X, q (a (Multiplicative.ofAdd X)) = j (lieGroupExp (I := Chart T) (c.symm X))) ∧
      (∀ X, a (Multiplicative.ofAdd X) = lieGroupExp (I := Ihat)
        (r.symm (LieGroups.homLieDifferential (I := Chart T) (J := I) j (c.symm X)))) ∧
      ∀ (f : V T → Ghat), Continuous f → f 0 = 1 →
        (∀ X, q (f X) = j (lieGroupExp (I := Chart T) (c.symm X))) →
        f = fun X ↦ a (Multiplicative.ofAdd X) := by
  dsimp only
  let positiveCoverTargetTopological : IsTopologicalGroup Ghat :=
    topologicalGroup_of_lieGroup Ihat ∞
  let c := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
  let chat := LieGroups.lieAlgebraModelEquiv (I := Ihat) (G := Ghat)
  obtain ⟨r, _, hr, _, _⟩ := exists_real_complex_lieEquiv_of_localDiffeomorph Ihat I q hd
  let u := LieGroups.homLieDifferential (I := Chart T) (J := I) j
  let v := r.symm.toLinearMap.comp (u.toLinearMap.comp c.symm.toLinearMap)
  let L : V T →L[ℝ] Ehat := (chat.toLinearMap.comp v).toContinuousLinearMap
  let a₀ (X : V T) : Ghat := lieGroupExp (I := Ihat) (v X)
  have ha : ContMDiff 𝓘(ℝ, V T) Ihat ∞ a₀ := by
    have hexp : ContMDiff 𝓘(ℝ, Ehat) Ihat ∞
        (fun X : Ehat ↦ lieGroupExp (I := Ihat) (chat.symm X)) := by
      simpa only [lieGroupExp_eq_lieExp] using
        (LieGroups.lieExp_contMDiff_model (I := Ihat) (G := Ghat))
    have hL : ContMDiff 𝓘(ℝ, V T) 𝓘(ℝ, Ehat) ∞ L := L.contMDiff
    have heq : (fun X ↦ lieGroupExp (I := Ihat) (chat.symm (L X))) = a₀ := by
      funext X
      exact congrArg (lieGroupExp (I := Ihat) (G := Ghat)) (chat.symm_apply_apply (v X))
    rw [← heq]
    exact hexp.comp hL
  have hzero : a₀ 0 = 1 := by simp only [a₀, map_zero, lieGroupExp_zero]
  have hproj (X : V T) : q (a₀ X) = j (lieGroupExp (I := Chart T) (c.symm X)) := by
    have hqexp : q (a₀ X) = lieGroupExp (I := I)
        (LieGroups.homLieDifferential (I := Ihat) (J := I) q (v X)) :=
      lieGroupExp_naturality q hd.contMDiff (v X)
    have hdiff : LieGroups.homLieDifferential (I := Ihat) (J := I) q (v X) =
        u (c.symm X) := (hr (v X)).symm.trans (r.apply_symm_apply _)
    have hjexp : j (lieGroupExp (I := Chart T) (c.symm X)) =
        lieGroupExp (I := I) (u (c.symm X)) := lieGroupExp_naturality j hjs (c.symm X)
    exact hqexp.trans ((congrArg (lieGroupExp (I := I) (G := G)) hdiff).trans hjexp.symm)
  have hadd (X Y : V T) : a₀ (X + Y) = a₀ X * a₀ Y := by
    have he := hq.eq_of_comp_eq
      (g₁ := fun z : V T × V T ↦ a₀ (z.1 + z.2))
      (g₂ := fun z : V T × V T ↦ a₀ z.1 * a₀ z.2)
      (ha.continuous.comp (continuous_fst.add continuous_snd))
      ((ha.continuous.comp continuous_fst).mul (ha.continuous.comp continuous_snd))
      (by
        funext z
        simp only [Function.comp_apply, hproj, map_mul, map_add,
          positive_torus_exp_add T hT])
      (0, 0) (by simp only [zero_add, hzero, one_mul])
    exact congrFun he (X, Y)
  let a : Multiplicative (V T) →* Ghat := {
    toFun := fun X ↦ a₀ X.toAdd
    map_one' := hzero
    map_mul' := fun X Y ↦ hadd X.toAdd Y.toAdd }
  have hinj : Function.Injective a := by
    intro X Y h
    have hqxy := congrArg q h
    have he : j (lieGroupExp (I := Chart T) (c.symm X.toAdd)) =
        j (lieGroupExp (I := Chart T) (c.symm Y.toAdd)) :=
      (hproj X.toAdd).symm.trans (hqxy.trans (hproj Y.toAdd))
    exact congrArg Multiplicative.ofAdd
      (c.symm.injective ((injective_splitTorus_lieGroupExp T hT) (hj he)))
  refine ⟨r, a, hr, ha, hinj, hproj, (fun _ ↦ rfl), ?_⟩
  intro f hf hf0 hfp
  exact hq.eq_of_comp_eq hf ha.continuous
    (by funext X; exact (hfp X).trans (hproj X).symm) 0 (hf0.trans hzero.symm)

end Langlands.RealCoveringGroups
