import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeSmooth
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeTangentMatrices
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointTangent

/-! # Real tangent vectors and the symplectic infinitesimal matrices -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Scheme
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj Manifold

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)

local instance symplecticTangentOver (r : ℕ) :
    (symplecticGroupScheme ℝ r).X.left.Over S := ⟨(symplecticGroupScheme ℝ r).X.hom⟩

local instance symplecticTangentGrp (r : ℕ) :
    GrpObj ((symplecticGroupScheme ℝ r).X.left.asOver S) := (symplecticGroupScheme ℝ r).grp

local instance symplecticTangentSmooth (r : ℕ) :
    Smooth ((symplecticGroupScheme ℝ r).X.left ↘ S) := symplecticGroupScheme_smooth ℝ r

local instance symplecticTangentTopology (r : ℕ) :
    TopologicalSpace (points ℝ (symplecticGroupScheme ℝ r).X.left ℝ) :=
  realPointsTopology (symplecticGroupScheme ℝ r).X.left

local instance symplecticTangentCharts (r : ℕ) :
    ChartedSpace (Fin (realPointsDimension (symplecticGroupScheme ℝ r).X.left) → ℝ)
      (points ℝ (symplecticGroupScheme ℝ r).X.left ℝ) :=
  realPointsChartedSpace (symplecticGroupScheme ℝ r).X.left

variable (r : ℕ)

local notation "G" => Over.left (Grp.X (symplecticGroupScheme ℝ r))
local notation "J" => Fin r ⊕ Fin r
local notation "I" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
local notation "Tangent" => GroupLieAlgebra I (points ℝ G ℝ)
local notation "sp" => LieAlgebra.Symplectic.sp (Fin r) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- Real tangent vectors at the identity are identified with the
infinitesimal matrices of the actual symplectic scheme.

Blueprint: unitary_shimura.symplectic_real_tangent_matrices
-/
def realSymplecticTangentMatrixEquiv : Tangent ≃ sp :=
  (Equiv.ofBijective (realPointTangent G (1 : points ℝ G ℝ))
    ⟨injective_realPointTangent_one G, surjective_realPointTangent_one G⟩).trans
      (symplecticTangentMatrixEquiv ℝ ℝ r)

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension and rescaling of the dual number parameter apply to
the entries of the infinitesimal symplectic matrix.

Blueprint: unitary_shimura.symplectic_real_tangent_matrices
-/
theorem realSymplecticTangentMatrixEquiv_baseChange
    (A : Type) [CommRing A] [Algebra ℝ A] (c : A) (X : Tangent) :
    let q := (realPointTangent G (1 : points ℝ G ℝ) X).val
    let q' := points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ A) c) q
    (Matrix.dualNumberEquiv (R := A) (n := J)
      (symplecticMatrixPointEquiv ℝ (DualNumber A) r q').val).snd =
      c • (realSymplecticTangentMatrixEquiv r X).val.map (algebraMap ℝ A) := by
  let q := (realPointTangent G (1 : points ℝ G ℝ) X).val
  let f := dualNumberBaseChange (Algebra.ofId ℝ A) c
  let q' := points.map ℝ G f q
  have h : (symplecticMatrixPointEquiv ℝ (DualNumber A) r q').val =
      (symplecticMatrixPointEquiv ℝ (DualNumber ℝ) r q).val.map f :=
    symplecticMatrixPointEquiv_precomp ℝ (DualNumber ℝ) r f q
  change (Matrix.dualNumberEquiv (R := A) (n := J)
    (symplecticMatrixPointEquiv ℝ (DualNumber A) r q').val).snd = _
  rw [h]
  ext i j
  change (f ((symplecticMatrixPointEquiv ℝ (DualNumber ℝ) r q).val i j)).snd =
    c * algebraMap ℝ A ((symplecticMatrixPointEquiv ℝ (DualNumber ℝ) r q).val i j).snd
  exact congrArg TrivSqZeroExt.snd (dualNumberBaseChange_apply (Algebra.ofId ℝ A) c _)

end Langlands.RealCoveringGroups
