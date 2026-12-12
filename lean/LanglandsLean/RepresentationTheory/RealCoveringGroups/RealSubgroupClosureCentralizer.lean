import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsSmoothMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterGroupCentralizer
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

attribute [local instance] RealGroupPoints.over RealGroupPoints.groupObject RealGroupPoints.topology
  RealGroupPoints.smooth RealGroupPoints.charts RealGroupPoints.lieGroup RealGroupPoints.hausdorff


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
  obtain ⟨n, ρ, hρi, hρ⟩ := exists_faithful_smooth_realMatrixRepresentation G
  let : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  let F := Subgroup.centralizer (Set.range (fun t : ℝ ↦ lieGroupExp (I := Chart G) (t • X)))
  have hfix : lieSubalgebraSubgroup B ≤ F := by
    apply (lieSubalgebraSubgroup_le_iff B F).mpr
    intro Y hY
    rw [← lieGroupExp_eq_lieExp]
    exact (mem_centralizer_exp_line_iff X _).mpr
      (lieAdjoint_lieGroupExp_eq_self_of_lie_eq_zero_of_faithful ρ hρ hρi X Y (hX Y hY))
  have hpfix (q : RP Q) : lieAdjoint (I := Chart G) (p q) X = X := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro ℓ
    obtain ⟨a, ha⟩ := exists_evaluation_lieAdjoint_coefficient G.X.left X ℓ
    let c : Γ(G.X.left, ⊤) :=
      G.X.hom.appTop ((Scheme.ΓSpecIso R).inv (ℓ X))
    have hc (x : RP G) : realPointsEvaluation G.X.left x c = ℓ X := by
      change (((Scheme.ΓSpecIso R).inv ≫ (G.X.hom.appTop ≫ x.left.appTop)) ≫
        (Scheme.ΓSpecIso R).hom) (ℓ X) = ℓ X
      rw [← Scheme.Hom.comp_appTop, Over.w x]
      simp [specOver]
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
      rw [hb, (mem_centralizer_exp_line_iff X x).mp (hfix hx), sub_self, map_zero])
    rw [← hb]
    exact eval_eq_zero_on_closure_points i b hb0 q
  have hp : ContMDiff (Chart Q) (Chart G) ∞ p := realGroupHom_smooth i
  apply lie_eq_zero_of_adjoint_exp_smul_fixed ρ hρ hρi
  intro t
  rw [← map_smul]
  exact (congrArg (fun g : RP G ↦ lieAdjoint (I := Chart G) g X)
    (lieGroupExp_naturality p hp (t • Z))).symm.trans (hpfix _)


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
  have hp : ContMDiff (Chart Q) (Chart G) ∞ p := realGroupHom_smooth i
  have hf : ContMDiff (Chart G) 𝓘(ℝ, ℝ) ∞ f := contMDiff_realPointsEvaluation G.X.left b
  have hfzero : f ∘ p = fun _ ↦ 0 :=
    funext fun q ↦ eval_eq_zero_on_closure_points i b ((hvan b).mpr hb) q
  have hc := mvfderiv_comp_apply_of_eq (1 : RP Q)
    (hf.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp)) p.map_one Z
  rw [hfzero] at hc
  change mvfderiv (Chart Q) (fun _ : RP Q ↦ (0 : ℝ)) (1 : RP Q) Z =
    mvfderiv (Chart G) f (1 : RP G) (homLieDifferential (I := Chart Q) (J := Chart G) p Z) at hc
  exact hc.symm.trans (by simp)

end Langlands.RealCoveringGroups
