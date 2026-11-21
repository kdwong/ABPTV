import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanDerivedIdealClosure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanRoots

/-! # The original split torus of the imaginary-parameter Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori LieGroups Matrix
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

local instance leviIdealClosureOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩

local instance leviIdealClosureGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) :=
  G.grp

local instance leviIdealClosureTopology (G : Grp (Over (Spec R))) : TopologicalSpace (RP G) :=
  realPointsTopology G.X.left

local instance leviIdealClosureSmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h

local instance leviIdealClosureCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (RP G) :=
  realPointsChartedSpace G.X.left

local instance leviIdealClosureLieGroup (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (RP G) :=
  realPoints_lieGroup G.X.left

local instance leviIdealClosureT2 (G : Grp (Over (Spec R))) [IsAffine G.X.left] :
    T2Space (RP G) := realPoints_t2Space G.X.left

local instance leviIdealClosureRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

attribute [local instance] LieRing.ofAssociativeRing

open LieAlgebra LieModule

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A homomorphism into a smooth affine group which factors through a
closed subgroup induces a homomorphism into that subgroup. Its
differential image is the inverse image of the ambient differential
image under the differentiated closed immersion.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_realDifferential_range_eq_comap_of_subgroup_factor
    (G A : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom] (j : A ⟶ G)
    (L : Subobject G)
    [IsAffine (L : Grp (Over (Spec R))).X.left]
    [Smooth (L : Grp (Over (Spec R))).X.hom]
    (hL : IsClosedSubgroupScheme G L)
    (hj : j.hom.hom ∈ subgroupSchemePoints G L A.X)
    (a : LieSubalgebra ℝ (Tangent G))
    (ha : (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom j)).toLinearMap.range =
      a.toSubmodule) :
    let M := (L : Grp (Over (Spec R)))
    let d := homLieHom (realGroupHom L.arrow) (realGroupHom_smooth L.arrow)
    ∃ k : A ⟶ M, k ≫ L.arrow = j ∧
      (homLieDifferential (I := Chart A) (J := Chart M) (realGroupHom k)).toLinearMap.range =
        (a.comap d).toSubmodule := by
  intro M d
  obtain ⟨v, hv⟩ := (mem_subgroupSchemePoints_iff G L A.X _).mp hj
  let i := L.arrow.hom.hom
  let : Mono i := inferInstanceAs (Mono ((Grp.forget (Over (Spec R))).map L.arrow))
  let : IsMonHom v :=
    { one_hom := by
        apply (cancel_mono i).mp
        rw [Category.assoc, hv, IsMonHom.one_hom, IsMonHom.one_hom]
      mul_hom := by
        apply (cancel_mono i).mp
        rw [Category.assoc, hv, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
          MonoidalCategory.tensorHom_comp_tensorHom_assoc, hv] }
  let k := Grp.homMk v
  have hk : k ≫ L.arrow = j := Grp.hom_ext _ _ hv
  have hr : (realGroupHom L.arrow).comp (realGroupHom k) = realGroupHom j := by
    apply MonoidHom.ext
    intro x
    change (x ≫ k.hom.hom) ≫ L.arrow.hom.hom = x ≫ j.hom.hom
    exact (Category.assoc x v L.arrow.hom.hom).trans (congrArg (fun f ↦ x ≫ f) hv)
  have hcomp (x : Tangent A) :
      d (homLieDifferential (I := Chart A) (J := Chart M) (realGroupHom k) x) =
        homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom j) x := by
    have h := homLieDifferential_comp (I := Chart A) (J := Chart M) (L := Chart G)
      (realGroupHom k) (realGroupHom L.arrow) (realGroupHom_smooth k) (realGroupHom_smooth L.arrow)
    rw [hr] at h
    exact (congrArg (fun D : Tangent A →L[ℝ] Tangent G ↦ D x) h).symm
  let g := L.arrow.hom.hom.left
  let : g.IsOver (Spec R) := ⟨L.arrow.hom.hom.w⟩
  let : IsMonHom (g.asOver (Spec R)) := by
    change IsMonHom L.arrow.hom.hom
    infer_instance
  let : IsClosedImmersion g := hL
  have hdi : Function.Injective d := injective_mfderiv_realPointsMap_one M.X.left g
  refine ⟨k, hk, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    change d (homLieDifferential (I := Chart A) (J := Chart M) (realGroupHom k) x) ∈ a
    rw [hcomp x]
    change homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom j) x ∈ a.toSubmodule
    rw [← ha]
    exact ⟨x, rfl⟩
  · intro X hX
    have hDX : d X ∈ a.toSubmodule := hX
    rw [← ha] at hDX
    obtain ⟨x, hx⟩ := hDX
    exact ⟨x, hdi ((hcomp x).trans hx)⟩


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The original split torus factors through the imaginary-parameter
Levi with differential image a Cartan subalgebra of the Levi.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_splitTorusFactor_cartan_imaginaryParameterLevi
    (G A : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom] (j : A ⟶ G) (hA : IsSplitTorus ℝ A)
    [FiniteDimensional ℝ (Tangent G)] [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom j)).toLinearMap.range =
      a.toSubmodule) (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G)
    [IsAffine (L : Grp (Over (Spec R))).X.left]
    [Smooth (L : Grp (Over (Spec R))).X.hom]
    (hL : L = algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G))) :
    let M := (L : Grp (Over (Spec R)))
    let d := homLieHom (realGroupHom L.arrow) (realGroupHom_smooth L.arrow)
    let b := a.comap d
    b.IsCartanSubalgebra ∧ ∃ k : A ⟶ M, k ≫ L.arrow = j ∧
      (homLieDifferential (I := Chart A) (J := Chart M) (realGroupHom k)).toLinearMap.range =
        b.toSubmodule := by
  intro M d b
  have hclosed : IsClosedSubgroupScheme G L := hL ▸
    isClosedSubgroupScheme_algebraicRealPointCentralizer G _
  have hH : (imaginaryParameterElement a ν : Tangent G) ∈
      (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom j)).toLinearMap.range := by
    rw [ha]
    exact (imaginaryParameterElement a ν).property
  have hj : j.hom.hom ∈ subgroupSchemePoints G L A.X := by
    rw [hL]
    exact mem_algebraicCentralizer_exp_splitTorus j hA _ hH
  have hpts : subgroupSchemePoints G L (specOver ℝ ℝ) = imaginaryParameterGroupCentralizer a ν := by
    rw [hL]
    exact subgroupSchemePoints_algebraicCentralizer_imaginaryParameter j hA a ha ν
  have hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule :=
    algebraicCentralizer_realDifferential_range_eq_imaginaryParameterCentralizer a ν L hL hpts
  let g := L.arrow.hom.hom.left
  let : g.IsOver (Spec R) := ⟨L.arrow.hom.hom.w⟩
  let : IsMonHom (g.asOver (Spec R)) := by
    change IsMonHom L.arrow.hom.hom
    infer_instance
  let : IsClosedImmersion g := hclosed
  have hdi : Function.Injective d := injective_mfderiv_realPointsMap_one M.X.left g
  exact ⟨(exists_cartanEquiv_imaginaryParameterLevi a ν d hdi hd).1,
    exists_realDifferential_range_eq_comap_of_subgroup_factor G A j L hclosed hj a ha⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Each ideal of the derived Lie algebra of the original imaginary-parameter
Levi has a smooth geometrically connected algebraic closure in the Levi
with the prescribed differential image.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_derivedIdealClosure_imaginaryParameterLevi
    (G A : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom] (j : A ⟶ G) (hA : IsSplitTorus ℝ A)
    [FiniteDimensional ℝ (Tangent G)] [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom j)).toLinearMap.range =
      a.toSubmodule) (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G)
    [IsAffine (L : Grp (Over (Spec R))).X.left]
    [Smooth (L : Grp (Over (Spec R))).X.hom]
    (hL : L = algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)))
    [HasCentralRadical ℝ (Tangent (L : Grp (Over (Spec R))))]
    (I : LieIdeal ℝ (derivedSeries ℝ (Tangent (L : Grp (Over (Spec R)))) 1)) :
    let M := (L : Grp (Over (Spec R)))
    ∃ (Q : Grp (Over (Spec R))) (i : Q ⟶ M) (hQa : IsAffine Q.X.left)
      (hQs : Smooth Q.X.hom),
      IsClosedImmersion i.hom.hom.left ∧ GeometricallyConnected Q.X.hom ∧
      let _ := hQa
      let _ := hQs
      let B := I.toLieSubalgebra.map (derivedSeries ℝ (Tangent M) 1).incl
      (homLieDifferential (I := Chart Q) (J := Chart M) (realGroupHom i)).toLinearMap.range =
        B.toSubmodule ∧
      ∀ b : Γ(M.X.left, ⊤), i.hom.hom.left.appTop b = 0 ↔
        ∀ x ∈ lieSubalgebraSubgroup B, realPointsEvaluation M.X.left x b = 0 := by
  intro M
  obtain ⟨hc, k, _, hk⟩ := exists_splitTorusFactor_cartan_imaginaryParameterLevi G A j hA a ha ν L hL
  let b := a.comap (homLieHom (realGroupHom L.arrow) (realGroupHom_smooth L.arrow))
  let : b.IsCartanSubalgebra := hc
  exact exists_realSubgroupClosure_differential_eq_derivedIdeal_of_cartanRange M A hA k b hk I
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Each ideal of the derived Lie algebra of the original imaginary-parameter
Levi has a smooth geometrically connected algebraic closure in the Levi
with the prescribed differential image.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_derivedIdealClosure_imaginaryParameterLevi_of_cartanInvolution
    (G A : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom] (j : A ⟶ G) (hA : IsSplitTorus ℝ A)
    [FiniteDimensional ℝ (Tangent G)] [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom j)).toLinearMap.range =
      a.toSubmodule) (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G)
    [IsAffine (L : Grp (Over (Spec R))).X.left]
    [Smooth (L : Grp (Over (Spec R))).X.hom]
    (hL : L = algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)))
    (θ : Tangent G ≃ₗ⁅ℝ⁆ Tangent G) (hθ : IsCartanInvolution θ)
    (hθa : ∀ x : a, θ (x : Tangent G) = -(x : Tangent G))
    (I : LieIdeal ℝ (derivedSeries ℝ (Tangent (L : Grp (Over (Spec R)))) 1)) :
    let M := (L : Grp (Over (Spec R)))
    ∃ (Q : Grp (Over (Spec R))) (i : Q ⟶ M) (hQa : IsAffine Q.X.left)
      (hQs : Smooth Q.X.hom),
      IsClosedImmersion i.hom.hom.left ∧ GeometricallyConnected Q.X.hom ∧
      let _ := hQa
      let _ := hQs
      let B := I.toLieSubalgebra.map (derivedSeries ℝ (Tangent M) 1).incl
      (homLieDifferential (I := Chart Q) (J := Chart M) (realGroupHom i)).toLinearMap.range =
        B.toSubmodule ∧
      ∀ b : Γ(M.X.left, ⊤), i.hom.hom.left.appTop b = 0 ↔
        ∀ x ∈ lieSubalgebraSubgroup B, realPointsEvaluation M.X.left x b = 0 := by
  intro M
  let : FiniteDimensional ℝ (Tangent M) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension M.X.left) → ℝ))
  let d := homLieHom (realGroupHom L.arrow) (realGroupHom_smooth L.arrow)
  have hpts : subgroupSchemePoints G L (specOver ℝ ℝ) = imaginaryParameterGroupCentralizer a ν := by
    rw [hL]
    exact subgroupSchemePoints_algebraicCentralizer_imaginaryParameter j hA a ha ν
  have hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule :=
    algebraicCentralizer_realDifferential_range_eq_imaginaryParameterCentralizer a ν L hL hpts
  let g := L.arrow.hom.hom.left
  let : g.IsOver (Spec R) := ⟨L.arrow.hom.hom.w⟩
  let : IsMonHom (g.asOver (Spec R)) := by
    change IsMonHom L.arrow.hom.hom
    infer_instance
  have hclosed : IsClosedSubgroupScheme G L :=
    hL ▸ isClosedSubgroupScheme_algebraicRealPointCentralizer G _
  let : IsClosedImmersion g := hclosed
  have hdi : Function.Injective d := injective_mfderiv_realPointsMap_one M.X.left g
  obtain ⟨θM, _, _, _, hrad⟩ := exists_cartanInvolution_data_imaginaryParameterLevi
    a ν d hdi hd θ hθ hθa
  let : HasCentralRadical ℝ (Tangent M) := hrad
  exact exists_derivedIdealClosure_imaginaryParameterLevi G A j hA a ha ν L hL I


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A smooth closed algebraic subgroup whose differential image is a
derived ideal has Lie algebra isomorphic to that ideal by its inclusion.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_lieEquiv_derivedIdeal_of_closedImmersion_differential_range
    (G Q : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine Q.X.left] [Smooth Q.X.hom] (i : Q ⟶ G) (hi : IsClosedImmersion i.hom.hom.left)
    (I : LieIdeal ℝ (derivedSeries ℝ (Tangent G) 1))
    (hRange : (homLieDifferential (I := Chart Q) (J := Chart G) (realGroupHom i)).toLinearMap.range =
      (I.toLieSubalgebra.map (derivedSeries ℝ (Tangent G) 1).incl).toSubmodule) :
    ∃ e : Tangent Q ≃ₗ⁅ℝ⁆ I, ∀ x : Tangent Q,
      (((e x : I) : derivedSeries ℝ (Tangent G) 1) : Tangent G) =
        homLieDifferential (I := Chart Q) (J := Chart G) (realGroupHom i) x := by
  let D := derivedSeries ℝ (Tangent G) 1
  let d := homLieHom (realGroupHom i) (realGroupHom_smooth i)
  let g := i.hom.hom.left
  let : g.IsOver (Spec R) := ⟨i.hom.hom.w⟩
  let : IsMonHom (g.asOver (Spec R)) := by
    change IsMonHom i.hom.hom
    infer_instance
  let : IsClosedImmersion g := hi
  have hdi : Function.Injective d := injective_mfderiv_realPointsMap_one Q.X.left g
  let j := D.incl.comp I.incl
  have hji : Function.Injective j := fun x y h ↦ Subtype.ext (Subtype.ext h)
  have hr : d.range = j.range := by
    apply LieSubalgebra.toSubmodule_injective
    change d.toLinearMap.range = _
    change d.toLinearMap.range =
      (I.toLieSubalgebra.map D.incl).toSubmodule at hRange
    rw [hRange]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
  have hs : (d.range : Set (Tangent G)) = (j.range : Set (Tangent G)) :=
    congrArg (fun T : LieSubalgebra ℝ (Tangent G) ↦ (T : Set (Tangent G))) hr
  let c := LieEquiv.ofEq d.range j.range hs
  let e := (d.equivRangeOfInjective hdi).trans (c.trans (j.equivRangeOfInjective hji).symm)
  refine ⟨e, fun x ↦ ?_⟩
  change j (e x) = d x
  have h := (j.equivRangeOfInjective hji).apply_symm_apply (c (d.equivRangeOfInjective hdi x))
  exact congrArg Subtype.val h
end Langlands.RealCoveringGroups
