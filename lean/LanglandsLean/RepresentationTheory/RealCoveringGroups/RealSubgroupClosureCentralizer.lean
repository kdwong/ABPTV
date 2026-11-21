import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneTorusReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Lie.AutomaticSmoothness
import LieGroups.ConnectedSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedIdealCentralizer

/-! # Centralizers and the Zariski closure of an immersed real subgroup -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry LieGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

local instance closureCentralizerOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩

local instance closureCentralizerGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) :=
  G.grp

local instance closureCentralizerTopology (G : Grp (Over (Spec R))) : TopologicalSpace (RP G) :=
  realPointsTopology G.X.left

local instance closureCentralizerSmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h

local instance closureCentralizerCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (RP G) :=
  realPointsChartedSpace G.X.left

local instance closureCentralizerLieGroup (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (RP G) :=
  realPoints_lieGroup G.X.left

local instance closureCentralizerT2 (G : Grp (Over (Spec R))) [IsAffine G.X.left] :
    T2Space (RP G) := realPoints_t2Space G.X.left

local instance closureCentralizerRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance closureCentralizerAlgebraicGroup (G : Grp (Over (Spec R)))
    [IsAffine G.X.left] [Smooth G.X.hom] : IsAlgebraicGroup G.X.left (Spec R) := by
  let : IsAffineHom (G.X.left ↘ Spec R) := isAffineHom_of_isAffine _
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- A regular function vanishing on a real subgroup also vanishes on the
real points of its Zariski closure. -/
private theorem eval_eq_zero_on_closure_points
    {G Q : Grp (Over (Spec R))} (i : Q ⟶ G) (b : Γ(G.X.left, ⊤))
    (h : i.hom.hom.left.appTop b = 0) (q : RP Q) :
    realPointsEvaluation G.X.left (q ≫ i.hom.hom) b = 0 := by
  have he := realPointsEvaluation_postcomp (G := Q.X.left) (H := G.X.left) i.hom.hom q b
  exact he.trans ((congrArg (realPointsEvaluation Q.X.left q) h).trans
    (map_zero ((Scheme.ΓSpecIso R).hom.hom.comp q.left.appTop.hom)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- If a tangent vector centralizes a Lie subalgebra, it centralizes the
differential image of the Zariski closure of its connected subgroup.

Blueprint: unitary_shimura.real_subgroup_closure
-/
theorem lie_eq_zero_of_mem_realSubgroupClosure_differential
    (G Q : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine Q.X.left] [Smooth Q.X.hom] (i : Q ⟶ G)
    (B : LieSubalgebra ℝ (Tangent G))
    (hvan : ∀ b : Γ(G.X.left, ⊤), i.hom.hom.left.appTop b = 0 ↔
      ∀ x ∈ lieSubalgebraSubgroup B, realPointsEvaluation G.X.left x b = 0)
    (X : Tangent G) (hX : ∀ Y ∈ B, ⁅X, Y⁆ = 0) (Z : Tangent Q) :
    let p : RP Q →* RP G := ((yonedaGrp.map i).app (op S)).hom
    ⁅homLieDifferential (I := Chart Q) (J := Chart G) p Z, X⁆ = 0 := by
  intro p
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let : T2Space (points ℝ G.X.left ℝ) := realPoints_t2Space G.X.left
  obtain ⟨n, ρ, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  let Fix : Subgroup (RP G) :=
    { carrier := {x | lieAdjoint (I := Chart G) x X = X}
      one_mem' := by
        change lieAdjoint (I := Chart G) 1 X = X
        rw [lieAdjoint_one, ContinuousLinearMap.id_apply]
      mul_mem' := by
        intro x y hx hy
        change lieAdjoint (I := Chart G) x X = X at hx
        change lieAdjoint (I := Chart G) y X = X at hy
        change lieAdjoint (I := Chart G) (x * y) X = X
        rw [lieAdjoint_mul, ContinuousLinearMap.comp_apply, hy, hx]
      inv_mem' := by
        intro x hx
        change lieAdjoint (I := Chart G) x X = X at hx
        change lieAdjoint (I := Chart G) x⁻¹ X = X
        conv_lhs => rw [← hx]
        rw [← ContinuousLinearMap.comp_apply, ← lieAdjoint_mul, inv_mul_cancel,
          lieAdjoint_one]
        rfl }
  have hfix : lieSubalgebraSubgroup B ≤ Fix := by
    apply (lieSubalgebraSubgroup_le_iff B Fix).mpr
    intro Y hY
    change lieAdjoint (I := Chart G) (lieExp Y) X = X
    rw [← lieGroupExp_eq_lieExp]
    exact lieAdjoint_lieGroupExp_eq_self_of_lie_eq_zero_of_faithful ρ hρ hρi X Y (hX Y hY)
  have hpfix (q : RP Q) : lieAdjoint (I := Chart G) (p q) X = X := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro ℓ
    obtain ⟨a, ha⟩ := exists_evaluation_lieAdjoint_coefficient G.X.left X ℓ
    let c : Γ(G.X.left, ⊤) :=
      G.X.hom.appTop ((Scheme.ΓSpecIso R).inv (ℓ X))
    have hc (x : RP G) : realPointsEvaluation G.X.left x c = ℓ X := by
      have hx : x.left ≫ G.X.hom = 𝟙 (Spec R) := by
        rw [Over.w x]
        simp [specOver]
      change (Scheme.ΓSpecIso R).hom (x.left.appTop (G.X.hom.appTop
        ((Scheme.ΓSpecIso R).inv (ℓ X)))) = ℓ X
      change (((Scheme.ΓSpecIso R).inv ≫ G.X.hom.appTop ≫ x.left.appTop) ≫
        (Scheme.ΓSpecIso R).hom) (ℓ X) = ℓ X
      have hc' : G.X.hom.appTop ≫ x.left.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, hx, Scheme.Hom.id_appTop]
      rw [hc', Category.comp_id, Iso.inv_hom_id]
      rfl
    let b := a - c
    have hb (x : RP G) : realPointsEvaluation G.X.left x b =
        ℓ (lieAdjoint (I := Chart G) x X - X) := by
      change ((Scheme.ΓSpecIso R).hom.hom.comp x.left.appTop.hom) b = _
      rw [show b = a - c from rfl, map_sub, map_sub]
      have ha' := ha x
      change ((Scheme.ΓSpecIso R).hom.hom.comp x.left.appTop.hom) a = _ at ha'
      rw [ha']
      exact congrArg (fun z : ℝ ↦ ℓ (lieAdjoint (I := Chart G) x X) - z) (hc x)
    have hb0 := (hvan b).mpr (fun x hx ↦ by
      rw [hb, show lieAdjoint (I := Chart G) x X = X from hfix hx, sub_self, map_zero])
    rw [← hb]
    exact eval_eq_zero_on_closure_points i b hb0 q
  let g := i.hom.hom.left
  let : g.IsOver (Spec R) := ⟨Over.w i.hom.hom⟩
  let : IsMonHom (g.asOver (Spec R)) := by
    change IsMonHom i.hom.hom
    infer_instance
  have hp : ContMDiff (Chart Q) (Chart G) ∞ p := contMDiff_realPointsMap Q.X.left g
  let Y := homLieDifferential (I := Chart Q) (J := Chart G) p Z
  have heq (t : ℝ) :
      lieAdjoint (I := Chart G) (lieGroupExp (I := Chart G) (t • Y)) X = X := by
    have he := lieGroupExp_naturality p hp (t • Z)
    change p (lieGroupExp (I := Chart Q) (t • Z)) =
      lieGroupExp (I := Chart G) (homLieDifferential (I := Chart Q) (J := Chart G) p (t • Z)) at he
    rw [map_smul] at he
    rw [← he]
    exact hpfix _
  let E := Fin (realPointsDimension G.X.left) → ℝ
  let v : E := (⁅Y, X⁆ : Tangent G)
  let x : E := X
  have hd := hasDerivAt_realPoints_lieAdjoint_exp G.X.left Y X
  rw [show (fun t : ℝ ↦ (lieAdjoint (I := Chart G) (lieGroupExp (I := Chart G) (t • Y)) X :
    Fin (realPointsDimension G.X.left) → ℝ)) = fun _ ↦ X from funext heq] at hd
  have h₁ : HasDerivAt (fun _ : ℝ ↦ x) v (0 : ℝ) := hd
  have h₂ : HasDerivAt (fun _ : ℝ ↦ x) (0 : E) (0 : ℝ) := hasDerivAt_const 0 x
  have hz : v = (0 : E) := h₁.unique h₂
  exact hz


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- The Lie algebra of the algebraic closure of the connected subgroup
of a derived ideal is contained in that ideal plus the ambient center.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem realSubgroupClosure_differential_le_center_sup_derivedIdeal
    (G Q : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine Q.X.left] [Smooth Q.X.hom] (i : Q ⟶ G)
    [LieAlgebra.HasCentralRadical ℝ (Tangent G)]
    (I : LieIdeal ℝ (LieAlgebra.derivedSeries ℝ (Tangent G) 1))
    (hvan : ∀ b : Γ(G.X.left, ⊤), i.hom.hom.left.appTop b = 0 ↔
      ∀ x ∈ lieSubalgebraSubgroup
        (I.toLieSubalgebra.map (LieAlgebra.derivedSeries ℝ (Tangent G) 1).incl),
        realPointsEvaluation G.X.left x b = 0) :
    let p : RP Q →* RP G := ((yonedaGrp.map i).app (op S)).hom
    (homLieDifferential (I := Chart Q) (J := Chart G) p).toLinearMap.range ≤
      (LieAlgebra.center ℝ (Tangent G)).toSubmodule ⊔
      (I.toLieSubalgebra.map (LieAlgebra.derivedSeries ℝ (Tangent G) 1).incl).toSubmodule := by
  intro p Y hY
  let : FiniteDimensional ℝ (Tangent G) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension G.X.left) → ℝ))
  let D := LieAlgebra.derivedSeries ℝ (Tangent G) 1
  let B := I.toLieSubalgebra.map D.incl
  let : LieAlgebra.IsKilling ℝ D := isKilling_derivedSeries
  obtain ⟨Z, rfl⟩ := hY
  apply mem_center_sup_derivedIdeal_of_lie_killingCompl_eq_zero I
  intro X
  apply lie_eq_zero_of_mem_realSubgroupClosure_differential G Q i B hvan
  rintro _ ⟨y, hy, rfl⟩
  have hdisj : Disjoint I I.killingCompl :=
    I.isCompl_killingCompl.disjoint
  have hz : ⁅X.val, y⁆ ∈ I ⊓ I.killingCompl :=
    ⟨lie_mem_right ℝ D I X.val y hy,
      lie_mem_left ℝ D I.killingCompl X.val y X.property⟩
  rw [hdisj.eq_bot] at hz
  exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hz)
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The differential of a regular function at the identity annihilates
the tangent image of the closure if the function vanishes on the
connected subgroup being closed.

Blueprint: unitary_shimura.real_subgroup_closure
-/
theorem mvfderiv_eval_eq_zero_on_realSubgroupClosure_differential
    (G Q : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine Q.X.left] [Smooth Q.X.hom] (i : Q ⟶ G)
    (B : LieSubalgebra ℝ (Tangent G))
    (hvan : ∀ b : Γ(G.X.left, ⊤), i.hom.hom.left.appTop b = 0 ↔
      ∀ x ∈ lieSubalgebraSubgroup B, realPointsEvaluation G.X.left x b = 0)
    (b : Γ(G.X.left, ⊤))
    (hb : ∀ x ∈ lieSubalgebraSubgroup B, realPointsEvaluation G.X.left x b = 0)
    (Z : Tangent Q) :
    let p : RP Q →* RP G := ((yonedaGrp.map i).app (op S)).hom
    mvfderiv (Chart G) (fun x : RP G ↦ realPointsEvaluation G.X.left x b) (1 : RP G)
      (homLieDifferential (I := Chart Q) (J := Chart G) p Z) = 0 := by
  intro p
  let f (x : RP G) := realPointsEvaluation G.X.left x b
  let g := i.hom.hom.left
  let : g.IsOver (Spec R) := ⟨Over.w i.hom.hom⟩
  let : IsMonHom (g.asOver (Spec R)) := by
    change IsMonHom i.hom.hom
    infer_instance
  have hp : ContMDiff (Chart Q) (Chart G) ∞ p := contMDiff_realPointsMap Q.X.left g
  have hf : ContMDiff (Chart G) 𝓘(ℝ, ℝ) ∞ f := contMDiff_realPointsEvaluation G.X.left b
  have hfzero : f ∘ p = fun _ ↦ 0 :=
    funext fun q ↦ eval_eq_zero_on_closure_points i b ((hvan b).mpr hb) q
  have hc := mvfderiv_comp_apply_of_eq (1 : RP Q)
    (hf.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp)) p.map_one Z
  rw [hfzero] at hc
  change mvfderiv (Chart Q) (fun _ : RP Q ↦ (0 : ℝ)) (1 : RP Q) Z =
    mvfderiv (Chart G) f (1 : RP G) (homLieDifferential (I := Chart Q) (J := Chart G) p Z) at hc
  exact hc.symm.trans (by simp)
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The differential of the algebraic closure of a derived ideal equals
the ideal if regular functions vanishing on its connected subgroup have
differentials that jointly separate the center.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem realSubgroupClosure_differential_eq_derivedIdeal_of_regularFunctions
    (G Q : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine Q.X.left] [Smooth Q.X.hom] (i : Q ⟶ G)
    [LieAlgebra.HasCentralRadical ℝ (Tangent G)]
    (I : LieIdeal ℝ (LieAlgebra.derivedSeries ℝ (Tangent G) 1))
    {Index : Type*} (b : Index → Γ(G.X.left, ⊤)) :
    let B := I.toLieSubalgebra.map (LieAlgebra.derivedSeries ℝ (Tangent G) 1).incl
    let p : RP Q →* RP G := ((yonedaGrp.map i).app (op S)).hom
    let d := homLieDifferential (I := Chart Q) (J := Chart G) p
    let δ (j : Index) := mvfderiv (Chart G)
      (fun x : RP G ↦ realPointsEvaluation G.X.left x (b j)) (1 : RP G)
    (∀ c : Γ(G.X.left, ⊤), i.hom.hom.left.appTop c = 0 ↔
      ∀ x ∈ lieSubalgebraSubgroup B, realPointsEvaluation G.X.left x c = 0) →
    B.toSubmodule ≤ d.toLinearMap.range →
    (∀ j x, x ∈ lieSubalgebraSubgroup B → realPointsEvaluation G.X.left x (b j) = 0) →
    (∀ Z ∈ LieAlgebra.center ℝ (Tangent G), (∀ j, δ j Z = 0) → Z = 0) →
    d.toLinearMap.range = B.toSubmodule := by
  intro B p d δ hvan hLower hb hZ
  have hδ (X : Tangent G) (hX : X ∈ d.toLinearMap.range) (j : Index) : δ j X = 0 := by
    obtain ⟨W, rfl⟩ := hX
    exact mvfderiv_eval_eq_zero_on_realSubgroupClosure_differential G Q i B hvan
      (b j) (fun x hx ↦ hb j x hx) W
  refine le_antisymm ?_ hLower
  intro X hX
  have hUpper := realSubgroupClosure_differential_le_center_sup_derivedIdeal G Q i I hvan hX
  obtain ⟨Z, hZmem, Y, hY, hsum⟩ := Submodule.mem_sup.mp hUpper
  have hZero : Z = 0 := hZ Z hZmem (fun j ↦ by
    have h := hδ X hX j
    rw [← hsum, map_add, hδ Y (hLower hY) j, add_zero] at h
    exact h)
  rw [hZero, zero_add] at hsum
  exact hsum ▸ hY

end Langlands.RealCoveringGroups