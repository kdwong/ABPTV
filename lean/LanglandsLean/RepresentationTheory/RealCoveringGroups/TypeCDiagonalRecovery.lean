import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticFamilyDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootParameters

/-! Recovering the diagonal Lie Cartan from the group comparison. -/

noncomputable section
open Matrix LieAlgebra
attribute [local instance] LieRing.ofAssociativeRing
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- An isomorphism sending the split Cartan to the symplectic diagonal
subgroup sends its actual Lie algebra to the diagonal Lie algebra. -/
theorem typeC_diagonalLieCartan_of_groupComparison
    {G E H F H' : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F H'}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    (A : Subgroup G) [ChartedSpace H' A] [LieGroup I' ∞ A] [BoundarylessManifold I' A]
    [LieGroup I (minSmoothness ℝ 3) G]
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) [a.IsCartanSubalgebra]
    (ha : IsSubgroupLieAlgebra (I := I) (IS := I') A a)
    (e : G ≃ₜ* Matrix.symplecticGroup (Fin (n + 1)) ℝ)
    (he : ∀ x, x ∈ A ↔ e x ∈ symplecticDiagonalMatrixSubgroup (Fin (n + 1)))
    (d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ)
    (hExp : ∀ (X : GroupLieAlgebra I G) (t : ℝ),
      ((e (lieGroupExp (I := I) (t • X))) : Matrix (Fin (n + 1) ⊕ Fin (n + 1))
        (Fin (n + 1) ⊕ Fin (n + 1)) ℝ) = NormedSpace.exp (t • (d X : Matrix (Fin (n + 1) ⊕ Fin (n + 1))
          (Fin (n + 1) ⊕ Fin (n + 1)) ℝ))) :
    ∀ X : GroupLieAlgebra I G, X ∈ a ↔ (d X : Matrix (Fin (n + 1) ⊕ Fin (n + 1))
      (Fin (n + 1) ⊕ Fin (n + 1)) ℝ).IsDiag := by
  classical
  let J := Fin (n + 1) ⊕ Fin (n + 1)
  let Mat := Matrix J J ℝ
  have forward (X : GroupLieAlgebra I G) (hX : X ∈ a) : (d X : Mat).IsDiag := by
    obtain ⟨Y, hY⟩ := (subgroupLieAlgebraEquiv A ha).surjective ⟨X, hX⟩
    have hY' : mfderiv I' I A.subtype (1 : A) Y = X := by
      rw [← subgroupLieAlgebraEquiv_apply A ha, hY]
    have hexp (t : ℝ) : (NormedSpace.exp (t • (d X : Mat))).IsDiag := by
      have he₁ : A.subtype (lieGroupExp (I := I') (t • Y)) = lieGroupExp (I := I) (t • X) := by
        rw [lieGroupExp_naturality A.subtype ha.1]
        rw [map_smul, hY']
      rw [← hExp X t, ← he₁]
      exact (he _).mp (lieGroupExp (I := I') (t • Y)).property
    intro i j hij
    let L : Mat →L[ℝ] ℝ :=
      ((LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ).comp
        (LinearMap.proj i : Mat →ₗ[ℝ] (J → ℝ))).toContinuousLinearMap
    have hD : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (d X : Mat))) (d X : Mat) 0 := by
      simpa using hasDerivAt_exp_smul_const (d X : Mat) (0 : ℝ)
    have hD' : HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • (d X : Mat))) i j)
        ((d X : Mat) i j) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 hD
    have hzero : (fun t : ℝ ↦ (NormedSpace.exp (t • (d X : Mat))) i j) = fun _ ↦ 0 :=
      funext fun t ↦ hexp t hij
    rw [hzero] at hD'
    exact hD'.unique (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
  intro X
  refine ⟨forward X, fun hX ↦ ?_⟩
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := a), LieSubalgebra.mem_normalizer_iff]
  intro Y hY
  have hD (A : Mat) (h : A.IsDiag) : A = Matrix.diagonal A.diag := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [h hij, Matrix.diagonal_apply_ne _ hij]
  have hcomm : Commute (d X : Mat) (d Y : Mat) := by
    rw [hD _ hX, hD _ (forward Y hY)]
    exact Matrix.commute_diagonal _ _
  have hz : ⁅X, Y⁆ = 0 := by
    apply d.injective
    change d ⁅X, Y⁆ = d 0
    rw [d.map_lie, map_zero]
    apply Subtype.ext
    exact sub_eq_zero.mpr hcomm.eq
  rw [hz]
  exact a.zero_mem

end Langlands.RealCoveringGroups
