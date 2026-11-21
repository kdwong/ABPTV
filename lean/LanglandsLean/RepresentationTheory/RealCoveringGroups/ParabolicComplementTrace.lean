import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith

/-! # The adjoint trace on a compact complement to the parabolic -/

noncomputable section

namespace Langlands.RealCoveringGroups

private theorem trace_of_linear_splitting {G U V : Type*}
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (i : U →ₗ[ℝ] G) (j : V →ₗ[ℝ] G) (r : G →ₗ[ℝ] U) (s : G →ₗ[ℝ] V)
    (h : i.comp r + j.comp s = LinearMap.id) (D : Module.End ℝ G) :
    LinearMap.trace ℝ G D =
      LinearMap.trace ℝ U (r.comp (D.comp i)) +
        LinearMap.trace ℝ V (s.comp (D.comp j)) := by
  calc
    _ = LinearMap.trace ℝ G (D.comp (i.comp r + j.comp s)) := by rw [h, LinearMap.comp_id]
    _ = LinearMap.trace ℝ G ((D.comp i).comp r) +
        LinearMap.trace ℝ G ((D.comp j).comp s) := by
      simp only [LinearMap.comp_add, map_add, LinearMap.comp_assoc]
    _ = _ := by rw [LinearMap.trace_comp_comm' r, LinearMap.trace_comp_comm' s]

set_option backward.isDefEq.respectTransparency false in
/-- For compatible parabolic and compact decompositions, the negative
adjoint trace on the compact complement equals the adjoint trace of the
parabolic component on the parabolic algebra. The compact component has
zero trace on the compact complement when its action has zero diagonal
block on the intersection and zero trace on the whole compact algebra.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem neg_trace_adjoint_parabolicComplement
    {G K C W : Type*}
    [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]
    [LieRing K] [LieAlgebra ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (P : LieSubalgebra ℝ G) (u : K →ₗ⁅ℝ⁆ G)
    (iC : C →ₗ[ℝ] K) (iW : W →ₗ[ℝ] K)
    (rP : G →ₗ[ℝ] P) (rW : G →ₗ[ℝ] W)
    (rC : K →ₗ[ℝ] C) (sW : K →ₗ[ℝ] W)
    (hG : P.incl.toLinearMap.comp rP + (u.toLinearMap.comp iW).comp rW = LinearMap.id)
    (hK : iC.comp rC + iW.comp sW = LinearMap.id)
    (hP : rP.comp P.incl.toLinearMap = LinearMap.id)
    (hW : rW.comp u.toLinearMap = sW)
    (hGtrace : ∀ X, LinearMap.trace ℝ G (LieAlgebra.ad ℝ G X) = 0)
    (hKtrace : ∀ X, LinearMap.trace ℝ K (LieAlgebra.ad ℝ K X) = 0)
    (hC : ∀ Z, rC.comp ((LieAlgebra.ad ℝ K (iW Z)).comp iC) = 0)
    (Y : P) (Z : W) :
    -LinearMap.trace ℝ W
      (rW.comp ((LieAlgebra.ad ℝ G ((Y : G) + u (iW Z))).comp
        (u.toLinearMap.comp iW))) =
      LinearMap.trace ℝ P (LieAlgebra.ad ℝ P Y) := by
  let D := LieAlgebra.ad ℝ G (Y : G)
  let F := LieAlgebra.ad ℝ G (u (iW Z))
  let H := LieAlgebra.ad ℝ K (iW Z)
  let j := u.toLinearMap.comp iW
  have hPG : D.comp P.incl.toLinearMap = P.incl.toLinearMap.comp (LieAlgebra.ad ℝ P Y) := by
    ext z
    rfl
  have hPP : rP.comp (D.comp P.incl.toLinearMap) = LieAlgebra.ad ℝ P Y := by
    rw [hPG, ← LinearMap.comp_assoc, hP, LinearMap.id_comp]
  have hpt := trace_of_linear_splitting P.incl.toLinearMap j rP rW hG D
  have hzG : LinearMap.trace ℝ G D = 0 := hGtrace _
  rw [hzG, hPP] at hpt
  have hFu : rW.comp (F.comp j) = sW.comp (H.comp iW) := by
    ext w
    change rW ⁅u (iW Z), u (iW w)⁆ = sW ⁅iW Z, iW w⁆
    rw [← u.map_lie]
    exact DFunLike.congr_fun hW _
  have hkt := trace_of_linear_splitting iC iW rC sW hK H
  have hzK : LinearMap.trace ℝ K H = 0 := hKtrace _
  have hC' : rC.comp (H.comp iC) = 0 := hC Z
  rw [hzK, hC', map_zero, zero_add] at hkt
  have hFt : LinearMap.trace ℝ W (rW.comp (F.comp j)) = 0 := by
    rw [hFu]
    exact hkt.symm
  change -LinearMap.trace ℝ W
      (rW.comp ((LieAlgebra.ad ℝ G ((Y : G) + u (iW Z))).comp j)) = _
  have hsum : LieAlgebra.ad ℝ G ((Y : G) + u (iW Z)) = D + F := map_add _ _ _
  rw [hsum, LinearMap.add_comp, LinearMap.comp_add, map_add, hFt, add_zero]
  linarith only [hpt]

/-- The sum of the diagonal coefficients obtained by differentiating the
compact projection of the adjoint action is the negative trace of the
compressed adjoint endomorphism.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem sum_parabolicComplement_bracket_coeff_eq_neg_trace
    {G W J : Type*} [LieRing G] [LieAlgebra ℝ G]
    [AddCommGroup W] [Module ℝ W] [Fintype J]
    (e : Module.Basis J ℝ W) (i : W →ₗ[ℝ] G) (r : G →ₗ[ℝ] W) (X : G) :
    (∑ j, e.repr (r ⁅i (e j), X⁆) j) =
      -LinearMap.trace ℝ W (r.comp ((LieAlgebra.ad ℝ G X).comp i)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ e, Matrix.trace, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he : ⁅i (e j), X⁆ = -⁅X, i (e j)⁆ := (lie_skew (x := i (e j)) (y := X)).symm
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LieAlgebra.ad_apply, he, map_neg, Finsupp.neg_apply]

end Langlands.RealCoveringGroups
