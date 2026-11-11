import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusCartanFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialPower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The logarithm of the positive factor of a split real torus

The exponential of the original torus is injective and has image the identity
component. Its inverse on that component gives the split logarithm of every
real torus point after removal of the square-one factor.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Topology ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 1500000

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

local instance torusLogOver (T : Grp (Over (Spec R))) : T.X.left.Over (Spec R) := ⟨T.X.hom⟩
local instance torusLogGrpObj (T : Grp (Over (Spec R))) :
    GrpObj (T.X.left.asOver (Spec R)) := T.grp
local instance torusLogTopology (T : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ T.X) := realPointsTopology T.X.left
local instance torusLogTopologicalGroup (T : Grp (Over (Spec R))) [IsAffine T.X.left] :
    IsTopologicalGroup (S ⟶ T.X) := realPoints_isTopologicalGroup (G := T.X.left)
local notation "V" T:arg => (Fin (realPointsDimension (Over.left (Grp.X T))) → ℝ)
local notation "Chart" T:arg => 𝓘(ℝ, V T)
local instance torusLogCharts (T : Grp (Over (Spec R))) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ Spec R)] : ChartedSpace (V T) (S ⟶ T.X) :=
  realPointsChartedSpace T.X.left
local instance torusLogLieGroup (T : Grp (Over (Spec R))) [IsAffine T.X.left]
    [Smooth (T.X.left ↘ Spec R)] : LieGroup (Chart T) ∞ (S ⟶ T.X) :=
  realPoints_lieGroup T.X.left
local instance torusLogT2 (T : Grp (Over (Spec R))) [IsAffine T.X.left] :
    T2Space (S ⟶ T.X) := realPoints_t2Space T.X.left
local instance torusLogRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable (T : Grp (Over (Spec R))) (hT : IsSplitTorus ℝ T)
  [IsAffine T.X.left] [Smooth (T.X.left ↘ Spec R)]

local notation "𝔱" => GroupLieAlgebra (Chart T) (S ⟶ T.X)

private theorem torusExp_mem_component (X : 𝔱) :
    lieGroupExp (I := Chart T) X ∈ Subgroup.connectedComponentOfOne (S ⟶ T.X) := by
  change lieGroupExp (I := Chart T) X ∈ connectedComponent (1 : S ⟶ T.X)
  have h := (contMDiff_lieGroupExp_smul (I := Chart T) X).continuous.mapsTo_connectedComponent
    (0 : ℝ) (show (1 : ℝ) ∈ connectedComponent 0 by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  simpa only [zero_smul, lieGroupExp_zero, one_smul] using h

include hT

set_option backward.isDefEq.respectTransparency false in
private theorem torusExp_add (X Y : 𝔱) :
    lieGroupExp (I := Chart T) (X + Y) = lieGroupExp X * lieGroupExp Y := by
  let : CommGroup (S ⟶ T.X) :=
    { (inferInstance : Group (S ⟶ T.X)) with mul_comm := realPoints_mul_comm T hT }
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

set_option backward.isDefEq.respectTransparency false in
/-- The exponential of the original real split torus is injective.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem injective_splitTorus_lieGroupExp :
    Function.Injective (lieGroupExp (I := Chart T) (G := S ⟶ T.X)) := by
  have hhalf (X : 𝔱) (hX : lieGroupExp (I := Chart T) X = 1) :
      lieGroupExp (I := Chart T) ((1 / 2 : ℝ) • X) = 1 := by
    apply eq_one_of_mem_connectedComponent_one_and_sq_eq_one T hT
      (torusExp_mem_component T _)
    rw [← lieGroupExp_natCast_smul, smul_smul, Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, hX]
  have hker (X : 𝔱) (hX : lieGroupExp (I := Chart T) X = 1) : X = 0 := by
    have hpow (n : ℕ) : lieGroupExp (I := Chart T) (((1 / 2 : ℝ) ^ n) • X) = 1 := by
      induction n with
      | zero => simpa only [pow_zero, one_smul] using hX
      | succ n ih =>
        convert hhalf _ ih using 1
        congr 1
        rw [smul_smul, pow_succ, mul_comm]
    obtain ⟨Φ, hzero, hone, hΦ⟩ :=
      exists_lieGroupExp_localHomeomorph (I := Chart T) (G := S ⟶ T.X)
    have ht : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) • X) atTop (𝓝 (0 : 𝔱)) := by
      simpa only [zero_smul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).smul_const X
    obtain ⟨n, hn⟩ := (ht.eventually (Φ.open_source.mem_nhds hzero)).exists
    have he : ((1 / 2 : ℝ) ^ n) • X = 0 := by
      apply Φ.injOn hn hzero
      rw [← hΦ hn, hpow, hone]
    exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by norm_num))
  intro X Y h
  apply sub_eq_zero.mp
  apply hker
  rw [sub_eq_add_neg, torusExp_add T hT, lieGroupExp_neg, h, mul_inv_cancel]

set_option backward.isDefEq.respectTransparency false in
/-- The exponential image of the original real split torus is exactly its
identity component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem range_splitTorus_lieGroupExp :
    Set.range (lieGroupExp (I := Chart T) (G := S ⟶ T.X)) =
      Subgroup.connectedComponentOfOne (S ⟶ T.X) := by
  ext t
  constructor
  · rintro ⟨X, rfl⟩
    exact torusExp_mem_component T X
  · intro ht
    obtain ⟨p, hp⟩ := (mem_connectedComponent_one_iff_exists_square T hT t).mp ht
    obtain ⟨X, hX⟩ := square_eq_torus_lieGroupExp hT p
    exact ⟨X, hX.symm.trans hp⟩

set_option backward.isDefEq.respectTransparency false in
/-- The finite Cartan projection and the smooth logarithm of the positive
factor give the original torus point as their product. Both projections have
their prescribed restrictions to the square-one subgroup and the identity
component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_smooth_splitTorus_cartan_logarithm
    (M : Subgroup (S ⟶ T.X)) (hM : ∀ x, x ∈ M ↔ x ^ 2 = 1) :
    ∃ m : (S ⟶ T.X) →* M, ∃ logA : (S ⟶ T.X) →* Multiplicative 𝔱,
      Continuous m ∧ ContMDiff (Chart T) 𝓘(ℝ, V T) ∞
        (fun t ↦ LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := S ⟶ T.X)
          (logA t).toAdd) ∧
      (∀ t, (m t : S ⟶ T.X) * lieGroupExp (I := Chart T) (logA t).toAdd = t) ∧
      (∀ t ∈ Subgroup.connectedComponentOfOne (S ⟶ T.X), m t = 1) ∧
      (∀ t : M, m t = t ∧ logA t = 1) := by
  classical
  obtain ⟨m, a, hmc, _, hprod, hmC, hmM⟩ :=
    exists_continuous_splitTorus_cartan_factors T hT M hM
  have hexists (t : S ⟶ T.X) :
      ∃ X : 𝔱, lieGroupExp (I := Chart T) X = (a t : S ⟶ T.X) := by
    have h := (a t).property
    change (a t : S ⟶ T.X) ∈
      (Subgroup.connectedComponentOfOne (S ⟶ T.X) : Set (S ⟶ T.X)) at h
    rw [← range_splitTorus_lieGroupExp T hT] at h
    exact h
  let L (t : S ⟶ T.X) : 𝔱 := (hexists t).choose
  have hL (t : S ⟶ T.X) : lieGroupExp (I := Chart T) (L t) = (a t : S ⟶ T.X) :=
    (hexists t).choose_spec
  have hinj := injective_splitTorus_lieGroupExp T hT
  have hL1 : L 1 = 0 := by
    apply hinj
    rw [hL, map_one, lieGroupExp_zero]
    rfl
  have hLmul (x y : S ⟶ T.X) : L (x * y) = L x + L y := by
    apply hinj
    rw [hL, map_mul, torusExp_add T hT, hL, hL]
    rfl
  let logA : (S ⟶ T.X) →* Multiplicative 𝔱 :=
    { toFun := fun t ↦ Multiplicative.ofAdd (L t)
      map_one' := congrArg Multiplicative.ofAdd hL1
      map_mul' := fun x y ↦ congrArg Multiplicative.ofAdd (hLmul x y) }
  let C := Subgroup.connectedComponentOfOne (S ⟶ T.X)
  let : LocallyConnectedSpace (S ⟶ T.X) := ChartedSpace.locallyConnectedSpace (V T) _
  have hopen : IsOpen (C : Set (S ⟶ T.X)) := isOpen_connectedComponent
  have hLC (t : S ⟶ T.X) (ht : t ∈ C) : lieGroupExp (I := Chart T) (L t) = t := by
    have hp := hprod t
    rw [hmC t ht, Subgroup.coe_one, one_mul, ← hL] at hp
    exact hp
  let e := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := S ⟶ T.X)
  obtain ⟨Φ, hΦ0, hΦ1, hΦ⟩ :=
    LieGroups.exists_lieExp_localDiffeomorph_model (I := Chart T) (G := S ⟶ T.X)
  have hΦtarget : (1 : S ⟶ T.X) ∈ Φ.target := hΦ1 ▸ Φ.map_source hΦ0
  have hLeq (t : S ⟶ T.X) (ht : t ∈ Φ.target) (htC : t ∈ C) :
      L t = e.symm (Φ.symm t) := by
    apply hinj
    rw [hLC t htC, lieGroupExp_eq_lieExp]
    exact ((hΦ (Φ.map_target ht)).trans (Φ.right_inv ht)).symm
  have hs1 : ContMDiffAt (Chart T) 𝓘(ℝ, V T) ∞ (fun t ↦ e (L t)) 1 := by
    have hs := Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hΦtarget)
    apply hs.congr_of_eventuallyEq
    filter_upwards [Φ.open_target.mem_nhds hΦtarget, hopen.mem_nhds C.one_mem] with t ht htC
    exact (congrArg e (hLeq t ht htC)).trans (e.apply_symm_apply _)
  have hs : ContMDiff (Chart T) 𝓘(ℝ, V T) ∞ (fun t ↦ e (L t)) := by
    intro t
    have hmul : ContMDiffAt (Chart T) (Chart T) ∞
        (fun u : S ⟶ T.X ↦ t⁻¹ * u) t := contMDiff_const.mul contMDiff_id |>.contMDiffAt
    have hs' := hs1.comp_of_eq hmul (inv_mul_cancel t)
    have hsum : ContMDiffAt (Chart T) 𝓘(ℝ, V T) ∞
        (fun u ↦ e (L t) + e (L (t⁻¹ * u))) t := contMDiffAt_const.add hs'
    convert hsum using 1
    funext u
    have h := (congrArg e (hLmul t (t⁻¹ * u))).trans (map_add e _ _)
    rwa [mul_inv_cancel_left] at h
  refine ⟨m, logA, hmc, hs, ?_, hmC, ?_⟩
  · intro t
    rw [show (logA t).toAdd = L t from rfl, hL]
    exact hprod t
  · intro t
    refine ⟨hmM t, ?_⟩
    have hp := hprod t
    rw [hmM t] at hp
    have ha : (a t : S ⟶ T.X) = 1 := mul_left_cancel (hp.trans (mul_one t.val).symm)
    have hzero : L t = 0 := by
      apply hinj
      rw [hL, ha, lieGroupExp_zero]
    exact congrArg Multiplicative.ofAdd hzero

omit T hT in
set_option backward.isDefEq.respectTransparency false in
/-- For the original split Cartan defined by the Borel intersection, the
finite factor takes values in the original compact Cartan. It preserves
membership in the identity component of the ambient real group.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_splitCartan_logarithm
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    [IsAffine (P : Grp (Over (Spec R))).X.left]
    [Smooth ((P : Grp (Over (Spec R))).X.left ↘ Spec R)]
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ (P : Grp _))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [CompactSpace (cartanFixedSubgroup θ)] :
    let T : Grp (Over (Spec R)) := P
    let j : (S ⟶ T.X) →* (S ⟶ G.X) :=
      ((yonedaGrp.map P.arrow).app (Opposite.op S)).hom
    ∃ m : (S ⟶ T.X) →* compactCartanIntersection θ B,
      ∃ logA : (S ⟶ T.X) →* Multiplicative (GroupLieAlgebra (Chart T) (S ⟶ T.X)),
        Continuous m ∧ ContMDiff (Chart T) 𝓘(ℝ, V T) ∞
          (fun t ↦ LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := S ⟶ T.X)
            (logA t).toAdd) ∧
        (∀ t, (m t : S ⟶ G.X) * j (lieGroupExp (I := Chart T) (logA t).toAdd) = j t) ∧
        (∀ t, j t ∈ Subgroup.connectedComponentOfOne (S ⟶ G.X) →
          (m t : S ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (S ⟶ G.X)) := by
  dsimp only
  let T : Grp (Over (Spec R)) := P
  let j : (S ⟶ T.X) →* (S ⟶ G.X) :=
    ((yonedaGrp.map P.arrow).app (Opposite.op S)).hom
  let M := compactCartanIntersection θ B
  let M' := M.comap j
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : Mono P.arrow.hom.hom := Over.mono_of_mono_left P.arrow.hom.hom
  have hji : Function.Injective j := fun _ _ h ↦ (cancel_mono P.arrow.hom.hom).mp h
  have hjc : Continuous j := continuous_realPoints_postcomp P.arrow.hom.hom
  have hjA (t : S ⟶ T.X) : j t ∈ borelThetaIntersection θ B := by
    rw [hA]
    exact ⟨t, rfl⟩
  have hM' (t : S ⟶ T.X) : t ∈ M' ↔ t ^ 2 = 1 := by
    change j t ∈ M ↔ _
    rw [(cartanInvolution_inverts_splitCartan G P hP hT ϑ hϑ θ hreal B hA).2]
    simp only [hjA t, true_and]
    exact ⟨fun h ↦ hji (by simpa only [map_pow, map_one] using h),
      fun h ↦ by rw [← map_pow, h, map_one]⟩
  obtain ⟨m, logA, hmc, hlogs, hprod, _, _⟩ :=
    exists_smooth_splitTorus_cartan_logarithm T hT M' hM'
  let i : M' →* M :=
    { toFun := fun x ↦ ⟨j x, x.property⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun x y ↦ Subtype.ext (map_mul j x.val y.val) }
  have hic : Continuous i := (hjc.comp continuous_subtype_val).subtype_mk _
  refine ⟨i.comp m, logA, hic.comp hmc, hlogs, ?_, ?_⟩
  · intro t
    exact (map_mul j _ _).symm.trans (congrArg j (hprod t))
  · intro t ht
    let C := Subgroup.connectedComponentOfOne (S ⟶ G.X)
    have hpos : j (lieGroupExp (I := Chart T) (logA t).toAdd) ∈ C := by
      have hp := hjc.mapsTo_connectedComponent (1 : S ⟶ T.X)
        (torusExp_mem_component T (logA t).toAdd)
      rwa [map_one] at hp
    have hp := (map_mul j _ _).symm.trans (congrArg j (hprod t))
    change j (m t) * j (lieGroupExp (I := Chart T) (logA t).toAdd) = j t at hp
    have hm : j (m t) = j t * (j (lieGroupExp (I := Chart T) (logA t).toAdd))⁻¹ :=
      eq_mul_inv_iff_mul_eq.mpr hp
    change j (m t) ∈ C
    rw [hm]
    exact C.mul_mem ht (C.inv_mem hpos)

end Langlands.RealCoveringGroups
