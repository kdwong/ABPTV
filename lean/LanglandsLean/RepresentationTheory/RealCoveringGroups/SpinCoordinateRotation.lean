import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCoordinateMonomialAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPlaneSubgroups

/-! # The Clifford expression of the normalized coordinate rotations -/

noncomputable section

open Langlands.ClassicalAndExceptionalGroups CliffordAlgebra Matrix Module RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "M" => Matrix J J ℝ
local notation "b" => Pi.basisFun ℝ J
private local instance : CompleteSpace M := FiniteDimensional.complete ℝ _
private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

private theorem hasDerivAt_spinCoordinate_matrix (f : ℝ → M) (D : M)
    (h : ∀ i j, HasDerivAt (fun t ↦ f t i j) (D i j) 0) : HasDerivAt f D 0 := by
  let A : (J → J → ℝ) →L[ℝ] M := (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hd : HasDerivAt (fun t i j ↦ f t i j) (fun i j ↦ D i j) 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr (h i)
  exact A.hasFDerivAt.comp_hasDerivAt 0 hd

variable (s : ℝ)
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)
local notation "Cl" => CliffordAlgebra Q
local notation "v" => fun i : J ↦ CliffordAlgebra.ι Q (b i)

set_option backward.isDefEq.respectTransparency false in
/-- In the matrix convention of the normalized rank-one rotations, the
half-angle sine has bivector coefficient $s u_i u_j$. -/
theorem typeACoveredCompact_rotation_clifford
    [TopologicalSpace Cl] [IsModuleTopology ℝ Cl] (hs : s = 1 ∨ s = -1)
    (C : AlgebraicDoubleCover SO L) (hC : IsCoveringMap (C.proj : L → SO))
    (E : L ≃ₜ* spinGroup Q)
    (hE : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (E g) : Module.End ℝ (J → ℝ)))
    (e : U) (t : ℝ) :
    (E (typeACoveredCompactPlaneRotation C hC e t) : Cl) =
      Real.cos (t / 2) • (1 : Cl) + Real.sin (t / 2) • (s • (v (e (.inl 0)) * v (e (.inl 1)))) := by
  let i := e (.inl 0)
  let j := e (.inl 1)
  have hij : i ≠ j := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (e.injective h))
  have hs₀ : s ≠ 0 := by rcases hs with h | h <;> norm_num [h]
  have hs₁ : s⁻¹ = s := by rcases hs with h | h <;> norm_num [h]
  have hi : Q (b i) ≠ 0 := by simpa only [typeDCliffordCoordinate_sq] using hs₀
  have hj : Q (b j) = Q (b i) := by simp only [typeDCliffordCoordinate_sq]
  have ho := typeDCliffordCoordinate_ortho s i j hij
  obtain ⟨r, hrcont, hr⟩ := exists_spinCircularSubgroup Q (b i) (b j) hi hj ho
  let α (x : ℝ) : L := E.symm (r (Multiplicative.ofAdd (-x / 2)))
  have hc : Continuous α := E.symm.continuous.comp (hrcont.comp (continuous_neg.div_const 2))
  have h₀ : α 0 = 1 := by simp [α]
  have hadd (x y : ℝ) : α (x + y) = α x * α y := by
    dsimp only [α]
    rw [neg_add, add_div]
    change E.symm (r (Multiplicative.ofAdd (-x / 2) * Multiplicative.ofAdd (-y / 2))) = _
    rw [map_mul, map_mul]
  let D : M := Matrix.single i j 1 - Matrix.single j i 1
  let f (x : ℝ) : M := (C.proj (α x)).val
  let g (x : ℝ) : M := (typeACompactPlaneRotation e x).val
  have hd : HasDerivAt f D 0 := by
    apply hasDerivAt_spinCoordinate_matrix
    intro a d
    have hword := hasDerivAt_spinPlaneAction Q (b i) (b j) r Real.cos Real.sin
      Real.cos_zero Real.sin_zero (by simpa using Real.hasDerivAt_cos 0)
      (by simpa using Real.hasDerivAt_sin 0) Real.cos_neg Real.sin_neg hr (b d)
    have ha := (ContinuousLinearMap.proj a : (J → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hword
    have hh : HasDerivAt (fun x : ℝ ↦ -x / 2) (-1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.div_const 2
    have he := ha.comp_of_eq (x := (0 : ℝ)) hh (by norm_num)
    have hm (x : ℝ) : f x a d =
        ((spinVectorAction Q (r (Multiplicative.ofAdd (-x / 2))) :
          Module.End ℝ (J → ℝ)) (b d)) a := by
      rw [show f x = (C.proj (α x)).val from rfl, hE, LinearMap.toMatrixAlgEquiv'_apply]
      rw [show E (α x) = _ from E.apply_symm_apply _]
      simp only [Pi.basisFun_apply]
    simp only [Function.comp_def, ContinuousLinearMap.proj_apply, ← hm] at he
    have hD : (spinPlaneInfinitesimal Q (b i) (b j) (b d)) a * (-1 / 2) = D a d := by
      rw [show (spinPlaneInfinitesimal Q (b i) (b j) (b d)) =
          (2 : ℝ) • (orthogonalDiagonalGenerator (fun _ : J ↦ s) i j).mulVecLin (b d) from
        by
          simpa only [Pi.basisFun_apply, LinearMap.smul_apply] using
            LinearMap.congr_fun
              (spinPlaneInfinitesimal_weightedSumSquares (fun _ : J ↦ s) i j hs₀) (b d)]
      simp [D, orthogonalDiagonalGenerator, hs₀, Pi.basisFun_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_single_one, Matrix.col_apply]
      ring
    rwa [hD] at he
  have hg : HasDerivAt g D 0 :=
    hasDerivAt_spinCoordinate_matrix g D (typeACompactPlaneRotation_entry_hasDerivAt e)
  have hfg (x : ℝ) : C.proj (α x) = typeACompactPlaneRotation e x := by
    apply Subtype.ext
    change f x = g x
    rw [oneParameter_algebra_eq_exp f D (by simp [f, h₀])
      (fun y z ↦ by simp [f, hadd]) hd x,
      oneParameter_algebra_eq_exp g D (by simp [g])
        (fun y z ↦ congrArg Subtype.val (typeACompactPlaneRotation_add e y z)) hg x]
  let γ := typeACoveredCompactPlaneRotation C hC e
  have hγ : α = γ := hC.eq_of_comp_eq hc γ.continuous
    (funext fun x ↦ (hfg x).trans (typeACoveredCompactPlaneRotation_proj C hC e x).symm)
    (a := (0 : ℝ)) (h₀.trans (typeACoveredCompactPlaneRotation_zero C hC e).symm)
  change (E (γ t) : Cl) = _
  rw [← hγ]
  change (E (E.symm (r (Multiplicative.ofAdd (-t / 2)))) : Cl) = _
  rw [E.apply_symm_apply, hr, neg_div, Real.cos_neg, Real.sin_neg,
    typeDCliffordCoordinate_sq, hs₁, CliffordAlgebra.ι_mul_ι_comm_of_isOrtho ho]
  simp [i, j]

end Langlands.RealCoveringGroups
