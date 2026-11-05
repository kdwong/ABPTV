import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison

/-! # The dimension of the split Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Scheme
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open scoped ContDiff Manifold CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The dimension of the tangent space of the original split torus at the
identity is bounded by the rank of its character lattice. Evaluation of
the basis monomials separates its tangent vectors over the dual numbers.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem realPointsDimension_le_of_splitCartan_basis
    (T : Scheme) [T.Over (Spec R)] [GrpObj (T.asOver (Spec R))]
    [IsAffine T] [Smooth (T ↘ Spec R)]
    {L : Type} [AddCommGroup L] {r : ℕ} (b : Module.Basis (Fin r) ℤ L)
    (e : Grp.mk (T.asOver (Spec R)) ≅
      { X := diagGroupOver R L, grp := diagGroupOver.instGrpObj R L }) :
    realPointsDimension T ≤ r := by
  let V := Fin (realPointsDimension T) → ℝ
  let : TopologicalSpace (points ℝ T ℝ) := realPointsTopology T
  let : ChartedSpace V (points ℝ T ℝ) := realPointsChartedSpace T
  let I := 𝓘(ℝ, V)
  let D := diagGroupOver R L
  let Y := specOver ℝ (DualNumber ℝ)
  let j : T.asOver (Spec R) ⟶ D := e.hom.hom.hom
  let z (i : Fin r) : Γ(D.left, ⊤) :=
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℝ L))).inv (AddMonoidAlgebra.single (b i) 1)
  let u (i : Fin r) : Γ(T, ⊤) := j.left.appTop (z i)
  let d : V →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi fun i ↦
    (mvfderiv I (fun p : points ℝ T ℝ ↦ realPointsEvaluation T p (u i)) 1).toLinearMap
  have hd : Function.Injective d := by
    intro X X' h
    apply injective_realPointTangent_one T
    apply Subtype.ext
    let p : Y ⟶ T.asOver (Spec R) := (realPointTangent T (1 : points ℝ T ℝ) X).val
    let q : Y ⟶ T.asOver (Spec R) := (realPointTangent T (1 : points ℝ T ℝ) X').val
    let : Mono j := inferInstanceAs (Mono ((Grp.forget _).map e.hom))
    change p = q
    apply (cancel_mono j).mp
    apply (diagGroupPointsEquiv R L Y).injective
    apply MonoidHom.toAdditive.injective
    apply AddMonoidHom.toIntLinearMap_injective
    apply b.ext
    intro i
    apply congrArg Additive.ofMul
    apply Units.ext
    apply (Scheme.ΓSpecIso (.of (DualNumber ℝ))).commRingCatIsoToRingEquiv.injective
    have heval (x : Y ⟶ T.asOver (Spec R)) :
        (Scheme.ΓSpecIso (.of (DualNumber ℝ))).hom
            (↑(diagGroupPointsEquiv R L Y (x ≫ j) (Multiplicative.ofAdd (b i))) : Γ(Y.left, ⊤)) =
          pointAlgHom T x (u i) := by
      change (Scheme.ΓSpecIso (.of (DualNumber ℝ))).hom ((x ≫ j).left.appTop (z i)) = _
      rw [Over.comp_left, Scheme.Hom.comp_appTop]
      rfl
    change (Scheme.ΓSpecIso (.of (DualNumber ℝ))).hom
        (↑(diagGroupPointsEquiv R L Y (p ≫ j) (Multiplicative.ofAdd (b i))) : Γ(Y.left, ⊤)) =
      (Scheme.ΓSpecIso (.of (DualNumber ℝ))).hom
        (↑(diagGroupPointsEquiv R L Y (q ≫ j) (Multiplicative.ofAdd (b i))) : Γ(Y.left, ⊤))
    rw [heval, heval]
    change pointAlgHom T (realPointTangent T (1 : points ℝ T ℝ) X).val (u i) =
      pointAlgHom T (realPointTangent T (1 : points ℝ T ℝ) X').val (u i)
    rw [pointAlgHom_realTangent_coordinates, pointAlgHom_realTangent_coordinates]
    exact TrivSqZeroExt.ext rfl (congrFun h i)
  have h := LinearMap.finrank_le_finrank_of_injective hd
  simpa only [V, Module.finrank_fin_fun] using h

end Langlands.RealCoveringGroups
