import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticShortRootRotations

/-!
# Rescaling the symplectic root rotations

A diagonal coroot exponential removes the absolute values of the reciprocal
coefficients. The lifted path of conjugating matrices fixes the lifted
half-turn, so the remaining sign only reverses the rotation parameter.
-/

noncomputable section

open Matrix LieModule
open scoped Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "SMat" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

attribute [local instance] LieRing.ofAssociativeRing
local instance : CompleteSpace SMat := FiniteDimensional.complete ℝ _
local instance : NormedAlgebra ℚ SMat := NormedAlgebra.restrictScalars ℚ ℝ _

set_option backward.isDefEq.respectTransparency false in
private theorem exp_mul_of_lie_eq_smul (H X : SMat) (a : ℝ) (h : ⁅H, X⁆ = a • X) :
    NormedSpace.exp H * X = Real.exp a • (X * NormedSpace.exp H) := by
  change H * X - X * H = a • X at h
  have hscale (r : ℝ) (Z : SMat) : Z * algebraMap ℝ SMat r = r • Z :=
    (Algebra.commutes r Z).symm.trans (Algebra.smul_def r Z).symm
  have hs : SemiconjBy X (H + algebraMap ℝ SMat a) H := by
    change X * (H + algebraMap ℝ SMat a) = H * X
    rw [mul_add, hscale, add_comm]
    exact (sub_eq_iff_eq_add.mp h).symm
  have he := hs.exp_right.eq.symm
  rw [NormedSpace.exp_add_of_commute (Algebra.commutes a H).symm,
    ← NormedSpace.algebraMap_exp_comm, hscale, mul_smul_comm] at he
  simpa only [Real.exp_eq_exp_ℝ] using he

/-- Opposite reciprocal rescalings of standard root vectors are removed
up to a common sign by conjugation along a diagonal exponential line.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem exists_symplectic_rescale_root_exponentials
    (H : 𝔰𝔭) (X Y : SMat) (hH : (H : SMat).IsDiag)
    (hX : ⁅(H : SMat), X⁆ = (2 : ℝ) • X) (hY : ⁅(H : SMat), Y⁆ = (-2 : ℝ) • Y)
    (c : ℝ) (hc : c ≠ 0) :
    ∃ a : Multiplicative ℝ →* symplecticGroup ι ℝ,
      Continuous (fun t : ℝ ↦ a (Multiplicative.ofAdd t)) ∧
      (∀ t : ℝ, (a (Multiplicative.ofAdd t) : SMat).IsDiag) ∧
      ∀ t : ℝ, SemiconjBy (a (Multiplicative.ofAdd 1) : SMat)
        (NormedSpace.exp (t • (c • X - c⁻¹ • Y)))
        (NormedSpace.exp ((((if 0 < c then 1 else -1) : ℝ) * t) • (X - Y))) := by
  let k : ℝ := -Real.log |c| / 2
  let T : 𝔰𝔭 := k • H
  have hT : (T : SMat) = k • (H : SMat) := rfl
  obtain ⟨a, ha, he⟩ := exists_symplectic_exponentialHom (T : SMat) T.property
  refine ⟨a, ha, ?_, ?_⟩
  · intro t
    rw [he t, hT, smul_smul]
    rw [← hH.diagonal_diag, ← diagonal_smul, Matrix.exp_diagonal]
    exact isDiag_diagonal _
  · intro t
    let U := NormedSpace.exp (k • (H : SMat))
    rw [he 1, hT, one_smul]
    change SemiconjBy U _ _
    apply SemiconjBy.exp_right
    have hx := exp_mul_of_lie_eq_smul (k • (H : SMat)) X (k * 2)
      (by rw [smul_lie, hX, smul_smul])
    have hy := exp_mul_of_lie_eq_smul (k • (H : SMat)) Y (k * (-2))
      (by rw [smul_lie, hY, smul_smul])
    have hkx : k * 2 = -Real.log |c| := by dsimp [k]; ring
    have hky : k * (-2) = Real.log |c| := by dsimp [k]; ring
    rw [hkx, Real.exp_neg, Real.exp_log (abs_pos.mpr hc)] at hx
    rw [hky, Real.exp_log (abs_pos.mpr hc)] at hy
    let s : ℝ := if 0 < c then 1 else -1
    have hs₁ : c * |c|⁻¹ = s := by
      by_cases h : 0 < c
      · rw [abs_of_pos h, mul_inv_cancel₀ hc, show s = 1 by simp [s, h]]
      · have h' : c < 0 := lt_of_le_of_ne (le_of_not_gt h) hc
        rw [abs_of_neg h', inv_neg, mul_neg, mul_inv_cancel₀ hc,
          show s = -1 by simp [s, h]]
    have hs₂ : c⁻¹ * |c| = s := by
      by_cases h : 0 < c
      · rw [abs_of_pos h, inv_mul_cancel₀ hc, show s = 1 by simp [s, h]]
      · have h' : c < 0 := lt_of_le_of_ne (le_of_not_gt h) hc
        rw [abs_of_neg h', mul_neg, inv_mul_cancel₀ hc, show s = -1 by simp [s, h]]
    have hx' : U * (c • X) = s • (X * U) := by
      rw [mul_smul_comm, show U * X = _ from hx, smul_smul, hs₁]
    have hy' : U * (c⁻¹ • Y) = s • (Y * U) := by
      rw [mul_smul_comm, show U * Y = _ from hy, smul_smul, hs₂]
    change U * (t • (c • X - c⁻¹ • Y)) = ((s * t) • (X - Y)) * U
    rw [mul_smul_comm, mul_sub, hx', hy', ← smul_sub, ← sub_mul, smul_smul, smul_mul_assoc,
      mul_comm t s]

set_option backward.isDefEq.respectTransparency false in
/-- If the two continuous lifted rotations have reciprocal and unit
coefficients respectively, the endpoint of the former is the endpoint of the
latter at the signed angle. The projected half-turn belongs to the diagonal
Cartan, which forces its lift to be fixed by the conjugating path.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplectic_lift_pi_eq_of_rescaled_root_exponentials
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
    (hp : IsCoveringMap (C.proj : E → symplecticGroup ι ℝ))
    (H : 𝔰𝔭) (X Y : SMat) (hH : (H : SMat).IsDiag)
    (hX : ⁅(H : SMat), X⁆ = (2 : ℝ) • X) (hY : ⁅(H : SMat), Y⁆ = (-2 : ℝ) • Y)
    (c : ℝ) (hc : c ≠ 0) (γ ρ : ℝ → E)
    (hγ : Continuous γ) (hρ : Continuous ρ) (hγ₀ : γ 0 = 1) (hρ₀ : ρ 0 = 1)
    (hγp : ∀ t, (C.proj (γ t) : SMat) = NormedSpace.exp (t • (c • X - c⁻¹ • Y)))
    (hρp : ∀ t, (C.proj (ρ t) : SMat) = NormedSpace.exp (t • (X - Y)))
    (hπ : (C.proj (γ Real.pi) : SMat).IsDiag) :
    γ Real.pi = ρ ((((if 0 < c then 1 else -1) : ℝ)) * Real.pi) := by
  let s : ℝ := if 0 < c then 1 else -1
  obtain ⟨a, ha, hd, hs⟩ := exists_symplectic_rescale_root_exponentials H X Y hH hX hY c hc
  let b : C(ℝ, symplecticGroup ι ℝ) := ⟨_, ha⟩
  obtain ⟨l, ⟨hl₀, hlp⟩, _⟩ := hp.existsUnique_continuousMap_lifts b (0 : ℝ) (1 : E) (by
    change C.proj 1 = a 1
    rw [map_one, map_one])
  have hl (t : ℝ) : C.proj (l t) = a (Multiplicative.ofAdd t) := congrFun hlp t
  have hcomm := commute_of_projected_lift_curve C.proj hp l l.continuous hl₀ (γ Real.pi)
    (fun t ↦ by
      rw [hl t]
      have hdt := hd t
      apply Subtype.ext
      change Commute (a (Multiplicative.ofAdd t) : SMat) (C.proj (γ Real.pi) : SMat)
      rw [← hdt.diagonal_diag, ← hπ.diagonal_diag]
      exact commute_diagonal _ _) 1
  have he : (fun t : ℝ ↦ l 1 * γ t) = fun t : ℝ ↦ ρ (s * t) * l 1 := by
    apply hp.eq_of_comp_eq (continuous_const.mul hγ)
      ((hρ.comp (continuous_const.mul continuous_id)).mul continuous_const) (a := (0 : ℝ))
    · funext t
      change C.proj (l 1 * γ t) = C.proj (ρ (s * t) * l 1)
      rw [map_mul, map_mul, hl 1]
      apply Subtype.ext
      change (a (Multiplicative.ofAdd 1) : SMat) * (C.proj (γ t) : SMat) =
        (C.proj (ρ (s * t)) : SMat) * (a (Multiplicative.ofAdd 1) : SMat)
      rw [hγp t, hρp (s * t)]
      exact (hs t).eq
    · simp [hγ₀, hρ₀]
  exact mul_right_cancel (hcomm.eq.symm.trans (congrFun he Real.pi))

end Langlands.RealCoveringGroups
