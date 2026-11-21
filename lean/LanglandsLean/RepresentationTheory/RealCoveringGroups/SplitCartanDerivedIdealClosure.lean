import LanglandsLean.AlgebraicGroups.RootData.DerivedCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RegularFunctionOfMatrixRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelStableSplitTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupClosure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealSubgroupClosureCentralizer

/-! # Algebraic subgroups of derived ideals in the presence of a split Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori LieGroups Matrix
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

local instance splitIdealClosureOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩

local instance splitIdealClosureGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) :=
  G.grp

local instance splitIdealClosureTopology (G : Grp (Over (Spec R))) : TopologicalSpace (RP G) :=
  realPointsTopology G.X.left

local instance splitIdealClosureSmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h

local instance splitIdealClosureCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (RP G) :=
  realPointsChartedSpace G.X.left

local instance splitIdealClosureLieGroup (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (RP G) :=
  realPoints_lieGroup G.X.left

local instance splitIdealClosureT2 (G : Grp (Over (Spec R))) [IsAffine G.X.left] :
    T2Space (RP G) := realPoints_t2Space G.X.left

local instance splitIdealClosureRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

attribute [local instance] LieRing.ofAssociativeRing

local instance splitIdealClosureMatrixComplete (n : ℕ) : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) :=
  FiniteDimensional.complete ℝ _

local instance splitIdealClosureMatrixUnitsChartedSpace (n : ℕ) :
    ChartedSpace (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  Units.instChartedSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Regular determinants of restricted representations separate each
nonzero central tangent vector contained in the differential image of
a split torus, while vanishing on the connected derived subgroup.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
private theorem exists_matrixRestriction_of_central_mem_splitTorus
    (G A : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom]
    (hA : IsSplitTorus ℝ A) (j : A ⟶ G) (Z : Tangent G)
    (hZ : Z ∈ LieAlgebra.center ℝ (Tangent G))
    (hZ0 : Z ≠ 0) (z : Tangent A)
    (hz : homLieDifferential (I := Chart A) (J := Chart G)
      (show RP A →* RP G from ((yonedaGrp.map j).app (op S)).hom) z = Z) :
    ∃ (n m : ℕ) (f : G ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
      (hr : ContMDiff (Chart G) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
        (show RP G →* (Matrix (Fin n) (Fin n) ℝ)ˣ from generalLinearRealPointHom G.X.left n f))
      (P : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin m) ℝ)
      (D : Tangent G →ₗ⁅ℝ⁆ Matrix (Fin m) (Fin m) ℝ),
      P * U = 1 ∧
      (∀ X, (unitsLieAlgebraEquiv (A := Matrix (Fin n) (Fin n) ℝ)
        (homLieHom (show RP G →* (Matrix (Fin n) (Fin n) ℝ)ˣ from
          generalLinearRealPointHom G.X.left n f) hr X)) * U = U * D X) ∧
      (∀ X ∈ LieAlgebra.derivedSeries ℝ (Tangent G) 1, (D X).trace = 0) ∧
      (D Z).trace ≠ 0 := by
  let : IsAffineHom (G.X.left ↘ Spec R) := isAffineHom_of_isAffine _
  let : IsAlgebraicGroup G.X.left (Spec R) := inferInstance
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let : T2Space (points ℝ G.X.left ℝ) := realPoints_t2Space G.X.left
  obtain ⟨n, f₀, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let f : G ⟶ TauCeti.GeneralLinear.groupScheme ℝ n := f₀
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let r : RP G →* Mˣ := generalLinearRealPointHom G.X.left n f
  let : ChartedSpace M Mˣ := splitIdealClosureMatrixUnitsChartedSpace n
  have hr : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ r :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom r
      (continuous_generalLinearRealPointHom G.X.left n f)
  have hf' : IsClosedImmersion f.hom.hom.left := hf
  have hri : Function.Injective r :=
    @injective_generalLinearRealPointHom G.X.left _ _ n f hf'
  let : Finite r.ker := by rw [r.ker_eq_bot_iff.mpr hri]; infer_instance
  let d := (unitsLieAlgebraEquiv (A := M)).toLieHom.comp (homLieHom r hr)
  have hdi : Function.Injective d :=
    (unitsLieAlgebraEquiv (A := M)).injective.comp (injective_mfderiv_of_finite_ker r hr)
  let q : RP A →* RP G := ((yonedaGrp.map j).app (op S)).hom
  let g := j.hom.hom.left
  let : g.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
  let : IsMonHom (g.asOver (Spec R)) := by
    change IsMonHom j.hom.hom
    infer_instance
  have hq : ContMDiff (Chart A) (Chart G) ∞ q := contMDiff_realPointsMap A.X.left g
  let : TopologicalSpace (points ℝ A.X.left ℝ) := realPointsTopology A.X.left
  let : ChartedSpace (Fin (realPointsDimension A.X.left) → ℝ) (points ℝ A.X.left ℝ) :=
    realPointsChartedSpace A.X.left
  let rA : RP A →* Mˣ := generalLinearRealPointHom A.X.left n (j ≫ f)
  have hrAcomp : rA = r.comp q := by
    apply MonoidHom.ext
    intro x
    change TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ (x ≫ (j ≫ f).hom.hom) =
      TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ ((x ≫ j.hom.hom) ≫ f.hom.hom)
    rw [Grp.comp_hom_hom, Category.assoc]
  have hrA : ContMDiff (Chart A) 𝓘(ℝ, M) ∞ rA := by
    rw [hrAcomp]
    exact hr.comp hq
  let a := homLieDifferential (I := Chart A) (J := 𝓘(ℝ, M)) rA z
  have ha : unitsLieAlgebraEquiv (A := M) a = d Z := by
    have hcomp := congrArg (fun D : Tangent A →L[ℝ] GroupLieAlgebra 𝓘(ℝ, M) Mˣ ↦ D z)
      (homLieDifferential_comp (I := Chart A) (J := Chart G) (L := 𝓘(ℝ, M)) q r hq hr)
    have hqz : homLieDifferential (I := Chart A) (J := Chart G) q z = Z := hz
    change homLieDifferential (I := Chart A) (J := 𝓘(ℝ, M)) (r.comp q) z =
      homLieDifferential (I := Chart G) (J := 𝓘(ℝ, M)) r
        (homLieDifferential (I := Chart A) (J := Chart G) q z) at hcomp
    rw [hqz, ← hrAcomp] at hcomp
    exact congrArg (unitsLieAlgebraEquiv (A := M)) hcomp
  obtain ⟨e, w, he⟩ := exists_real_eigenbasis_of_splitTorus_matrix_differential A hA (j ≫ f) hrA z
  have hdZ : d Z ≠ 0 := fun h ↦ hZ0 (hdi (h.trans d.map_zero.symm))
  have he' (i : Fin n) : d Z *ᵥ e i = w i • e i := by
    rw [← ha]
    exact he i
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! hn
    apply hdZ
    apply Matrix.toLin'.injective
    apply e.ext
    intro i
    rw [map_zero]
    change d Z *ᵥ e i = 0
    rw [he' i, hn i, zero_smul]
  obtain ⟨m, P, U, D, hPU, hinter, htr, hsep⟩ :=
    exists_matrixRestriction_of_central_eigenvector d Z hZ (e i) (e.ne_zero i) (w i) hi (he' i)
  exact ⟨n, m, f, hr, P, U, D, hPU, hinter, htr, hsep⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Regular determinants of restricted representations separate each
nonzero central tangent vector contained in the differential image of
a split torus, while vanishing on the connected derived subgroup.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_regularFunction_vanishing_derived_of_central_mem_splitTorus
    (G A : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom]
    (hA : IsSplitTorus ℝ A) (j : A ⟶ G) (Z : Tangent G)
    (hZ : Z ∈ LieAlgebra.center ℝ (Tangent G))
    (hZ0 : Z ≠ 0) (z : Tangent A)
    (hz : homLieDifferential (I := Chart A) (J := Chart G)
      (show RP A →* RP G from ((yonedaGrp.map j).app (op S)).hom) z = Z) :
    ∃ b : Γ(G.X.left, ⊤),
      (∀ x ∈ lieSubalgebraSubgroup
          (LieAlgebra.derivedSeries ℝ (Tangent G) 1).toLieSubalgebra,
        realPointsEvaluation G.X.left x b = 0) ∧
      mvfderiv (Chart G) (fun x : RP G ↦ realPointsEvaluation G.X.left x b) 1 Z ≠ 0 := by
  obtain ⟨n, m, f, hr, P, U, D, hPU, hinter, htr, hsep⟩ :=
    exists_matrixRestriction_of_central_mem_splitTorus G A hA j Z hZ hZ0 z hz
  exact exists_regularFunction_of_matrixRestriction G f hr P U D Z hPU hinter htr hsep
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- A derived ideal in a reductive real algebraic group with split Cartan
has a smooth geometrically connected algebraic subgroup with exactly that
differential image. It is the Zariski closure of its connected immersed
subgroup.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_realSubgroupClosure_differential_eq_derivedIdeal_of_splitCartan
    (G A : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom] [LieAlgebra.HasCentralRadical ℝ (Tangent G)]
    (hA : IsSplitTorus ℝ A) (j : A ⟶ G)
    (hcenter : let q : RP A →* RP G := ((yonedaGrp.map j).app (op S)).hom
      (LieAlgebra.center ℝ (Tangent G)).toSubmodule ≤
        (homLieDifferential (I := Chart A) (J := Chart G) q).toLinearMap.range)
    (I : LieIdeal ℝ (LieAlgebra.derivedSeries ℝ (Tangent G) 1)) :
    ∃ (Q : Grp (Over (Spec R))) (i : Q ⟶ G) (hQa : IsAffine Q.X.left)
      (hQs : Smooth Q.X.hom),
      IsClosedImmersion i.hom.hom.left ∧ GeometricallyConnected Q.X.hom ∧
      let _ := hQa
      let _ := hQs
      let B := I.toLieSubalgebra.map (LieAlgebra.derivedSeries ℝ (Tangent G) 1).incl
      let p : RP Q →* RP G := ((yonedaGrp.map i).app (op S)).hom
      (homLieDifferential (I := Chart Q) (J := Chart G) p).toLinearMap.range = B.toSubmodule ∧
      ∀ b : Γ(G.X.left, ⊤), i.hom.hom.left.appTop b = 0 ↔
        ∀ x ∈ lieSubalgebraSubgroup B, realPointsEvaluation G.X.left x b = 0 := by
  let D := LieAlgebra.derivedSeries ℝ (Tangent G) 1
  let B := I.toLieSubalgebra.map D.incl
  obtain ⟨Q, i, hQa, hQs, hi, hc, hLower, hvan⟩ :=
    exists_realSubgroupClosure_lieSubalgebra_le_differential G B
  let _ := hQa
  let _ := hQs
  refine ⟨Q, i, hQa, hQs, hi, hc, ?_, hvan⟩
  let V := {b : Γ(G.X.left, ⊤) //
    ∀ x ∈ lieSubalgebraSubgroup D.toLieSubalgebra, realPointsEvaluation G.X.left x b = 0}
  apply realSubgroupClosure_differential_eq_derivedIdeal_of_regularFunctions G Q i I
    (fun b : V ↦ b.val) hvan hLower
  · intro b x hx
    apply b.property x
    apply lieSubalgebraSubgroup_mono (T := D.toLieSubalgebra) ?_ hx
    rintro _ ⟨v, -, rfl⟩
    exact v.property
  · intro Z hZ hzero
    by_contra hn
    obtain ⟨z, hz⟩ := hcenter hZ
    obtain ⟨b, hb, hsep⟩ :=
      exists_regularFunction_vanishing_derived_of_central_mem_splitTorus G A hA j Z hZ hn z hz
    exact hsep (hzero ⟨b, hb⟩)



set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The closure construction applies when the split torus differential
is a Cartan subalgebra of the original reductive Levi.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_realSubgroupClosure_differential_eq_derivedIdeal_of_cartanRange
    (G A : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom] [LieAlgebra.HasCentralRadical ℝ (Tangent G)]
    (hA : IsSplitTorus ℝ A) (j : A ⟶ G)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (ha : let q : RP A →* RP G := ((yonedaGrp.map j).app (op S)).hom
      (homLieDifferential (I := Chart A) (J := Chart G) q).toLinearMap.range = a.toSubmodule)
    (I : LieIdeal ℝ (LieAlgebra.derivedSeries ℝ (Tangent G) 1)) :
    ∃ (Q : Grp (Over (Spec R))) (i : Q ⟶ G) (hQa : IsAffine Q.X.left)
      (hQs : Smooth Q.X.hom),
      IsClosedImmersion i.hom.hom.left ∧ GeometricallyConnected Q.X.hom ∧
      let _ := hQa
      let _ := hQs
      let B := I.toLieSubalgebra.map (LieAlgebra.derivedSeries ℝ (Tangent G) 1).incl
      let p : RP Q →* RP G := ((yonedaGrp.map i).app (op S)).hom
      (homLieDifferential (I := Chart Q) (J := Chart G) p).toLinearMap.range = B.toSubmodule ∧
      ∀ b : Γ(G.X.left, ⊤), i.hom.hom.left.appTop b = 0 ↔
        ∀ x ∈ lieSubalgebraSubgroup B, realPointsEvaluation G.X.left x b = 0 := by
  apply exists_realSubgroupClosure_differential_eq_derivedIdeal_of_splitCartan G A hA j _ I
  dsimp only at ha ⊢
  rw [ha]
  exact Langlands.RootData.center_le_of_isCartanSubalgebra a


end Langlands.RealCoveringGroups
