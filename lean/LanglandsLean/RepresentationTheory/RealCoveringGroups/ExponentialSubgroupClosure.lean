import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealSubgroupClosure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import TauCeti.Geometry.Lie.AutomaticSmoothness
import LieGroups.LieSubalgebraIntegration

/-! # The algebraic closure of an immersed real subgroup -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry LieGroups
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

attribute [local instance] RealGroupPoints.over RealGroupPoints.groupObject RealGroupPoints.topology
  RealGroupPoints.smooth RealGroupPoints.charts RealGroupPoints.lieGroup RealGroupPoints.hausdorff

local instance idealClosureRegularity : ENat.LEInfty (minSmoothness ℝ 3) :=
  finiteLieDerivativeOrder

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The Zariski closure of the connected immersed subgroup of a Lie
subalgebra contains that subalgebra in its differential image.

Blueprint: unitary_shimura.real_subgroup_closure
-/
theorem exists_realSubgroupClosure_lieSubalgebra_le_differential
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    (B : LieSubalgebra ℝ (Tangent G)) :
    ∃ (Q : Grp (Over (Spec R))) (i : Q ⟶ G) (hQa : IsAffine Q.X.left)
      (hQs : Smooth Q.X.hom),
      IsClosedImmersion i.hom.hom.left ∧ GeometricallyConnected Q.X.hom ∧
      let _ := hQa
      let _ := hQs
      let p : RP Q →* RP G := ((yonedaGrp.map i).app (op S)).hom
      B.toSubmodule ≤ (homLieDifferential (I := Chart Q) (J := Chart G) p).toLinearMap.range ∧
      ∀ b : Γ(G.X.left, ⊤), i.hom.hom.left.appTop b = 0 ↔
        ∀ x ∈ lieSubalgebraSubgroup B, realPointsEvaluation G.X.left x b = 0 := by
  obtain ⟨A⟩ := nonempty_lieSubalgebraIntegration B
  let J := 𝓘(ℝ, lieSubalgebraModelSubmodule B)
  let u := A.presentation.toMonoidHom
  have hu : ContMDiff J (Chart G) ∞ u := A.presentation.contMDiff
  have huRange : u.range = lieSubalgebraSubgroup B :=
    A.subgroup_eq_lieSubalgebraSubgroup
  have hconn : IsPreconnected (u.range : Set (RP G)) :=
    isPreconnected_range hu.continuous
  obtain ⟨Q, i, hi, hQa, hQs, hQc, hfac, hvan⟩ :=
    exists_realSubgroupClosure G u.range hconn
  let _ := hi
  obtain ⟨v, hv, hv'⟩ := exists_continuous_hom_factor_realPoints_closedImmersion i u
    hu.continuous (fun x ↦ hfac ⟨u x, ⟨x, rfl⟩⟩)
  refine ⟨Q, i, hQa, hQs, hi, hQc, ?_, ?_⟩
  · let _ := hQa
    let _ := hQs
    let : CompleteSpace (lieSubalgebraModelSubmodule B) := FiniteDimensional.complete ℝ _
    let p : RP Q →* RP G := ((yonedaGrp.map i).app (op S)).hom
    have hp : ContMDiff (Chart Q) (Chart G) ∞ p := realGroupHom_smooth i
    have hvs : ContMDiff J (Chart Q) ∞ v :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom v hv
    have hpv : p.comp v = u := MonoidHom.ext hv'
    intro X hX
    have hmem : X ∈ A.presentation.lieAlgebra := A.lieAlgebra_eq.symm ▸ hX
    obtain ⟨Y, hY⟩ := (A.presentation.mem_lieAlgebra X).mp hmem
    refine ⟨homLieDifferential (I := J) (J := Chart Q) v Y, ?_⟩
    change homLieDifferential (I := Chart Q) (J := Chart G) p
      (homLieDifferential (I := J) (J := Chart Q) v Y) = X
    rw [← ContinuousLinearMap.comp_apply, ← homLieDifferential_comp v p hvs hp, hpv]
    exact hY
  · intro b
    simpa only [← huRange, Subtype.forall] using hvan b

end Langlands.RealCoveringGroups
