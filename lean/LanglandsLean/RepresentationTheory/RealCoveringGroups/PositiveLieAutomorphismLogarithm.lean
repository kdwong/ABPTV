import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanProductPositiveSpectrum
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The inner logarithm of the original positive Lie automorphism

The logarithm is the linear operator defined in an actual eigenbasis of
the original automorphism. Its action on every eigenspace is proved
from the original basis coordinates. Multiplication of eigenvalues
under the Lie bracket gives the derivation identity. Innerness follows
from the existing theorem for the original Killing Lie algebra.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra Module

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The original positive eigenvalues define a Lie derivation whose
restriction to each original eigenspace is multiplication by its real
logarithmic eigenvalue.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_lieDerivation_logarithm_of_positive_eigenbasis
    {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [Fintype ι]
    (T : L ≃ₗ⁅ℝ⁆ L) (b : Basis ι ℝ L) («λ» : ι → ℝ)
    (hpos : ∀ i, 0 < «λ» i) (heig : ∀ i, T (b i) = «λ» i • b i) :
    ∃ D : LieDerivation ℝ L L,
      (∀ i, D (b i) = Real.log («λ» i) • b i) ∧
      ∀ (μ : ℝ) (X : L), T X = μ • X → D X = Real.log μ • X := by
  classical
  let D : L →ₗ[ℝ] L := b.constr ℝ (fun i ↦ Real.log («λ» i) • b i)
  have hD (i : ι) : D (b i) = Real.log («λ» i) • b i := b.constr_basis _ _ i
  have hcoordT (i : ι) : (b.coord i).comp T.toLinearMap = «λ» i • b.coord i := by
    apply b.ext
    intro j
    by_cases hij : i = j
    · subst j
      simp [heig, Basis.coord_apply]
    · simp [heig, Basis.coord_apply, hij, Ne.symm hij]
  have hcoordD (i : ι) : (b.coord i).comp D = Real.log («λ» i) • b.coord i := by
    apply b.ext
    intro j
    by_cases hij : i = j
    · subst j
      simp [hD, Basis.coord_apply]
    · simp [hD, Basis.coord_apply, hij, Ne.symm hij]
  have hDeig (μ : ℝ) (X : L) (hX : T X = μ • X) :
      D X = Real.log μ • X := by
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    have ht : «λ» i * b.repr X i = μ * b.repr X i := by
      have ht := congrArg (fun f : L →ₗ[ℝ] ℝ ↦ f X) (hcoordT i)
      change b.coord i (T X) = «λ» i * b.coord i X at ht
      rw [hX, map_smul, smul_eq_mul] at ht
      simpa only [Basis.coord_apply] using ht.symm
    have hd := congrArg (fun f : L →ₗ[ℝ] ℝ ↦ f X) (hcoordD i)
    change b.repr (D X) i = b.repr (Real.log μ • X) i
    change b.coord i (D X) = b.coord i (Real.log μ • X)
    rw [show b.coord i (D X) = Real.log («λ» i) * b.coord i X from hd]
    simp only [map_smul, smul_eq_mul, Basis.coord_apply]
    by_cases hz : b.repr X i = 0
    · simp only [hz, mul_zero]
    · have «hλ» : «λ» i = μ := mul_right_cancel₀ hz ht
      rw [«hλ»]
  let F : L →ₗ[ℝ] L →ₗ[ℝ] L := LinearMap.mk₂ ℝ
    (fun X Y ↦ D ⁅X, Y⁆ - ⁅D X, Y⁆ - ⁅X, D Y⁆)
    (fun X Y Z ↦ by simp only [add_lie, map_add, lie_add]; module)
    (fun r X Y ↦ by simp only [smul_lie, map_smul, lie_smul]; module)
    (fun X Y Z ↦ by simp only [lie_add, map_add, add_lie]; module)
    (fun r X Y ↦ by simp only [lie_smul, map_smul, smul_lie]; module)
  have hF : F = 0 := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    have hbr : T ⁅b i, b j⁆ = («λ» i * «λ» j) • ⁅b i, b j⁆ := by
      rw [T.map_lie, heig, heig, smul_lie, lie_smul, smul_smul]
    have hdbr := hDeig («λ» i * «λ» j) ⁅b i, b j⁆ hbr
    rw [Real.log_mul (hpos i).ne' (hpos j).ne'] at hdbr
    change D ⁅b i, b j⁆ - ⁅D (b i), b j⁆ - ⁅b i, D (b j)⁆ = 0
    rw [hdbr, hD, hD, smul_lie, lie_smul, add_smul]
    abel
  let derivation : LieDerivation ℝ L L := {
    D with
    leibniz' := fun X Y ↦ by
      have hz : D ⁅X, Y⁆ - ⁅D X, Y⁆ - ⁅X, D Y⁆ = 0 :=
        congrArg (fun f : L →ₗ[ℝ] L →ₗ[ℝ] L ↦ f X Y) hF
      have hleib : D ⁅X, Y⁆ = ⁅D X, Y⁆ + ⁅X, D Y⁆ :=
        sub_eq_zero.mp (by simpa only [sub_sub] using hz)
      rw [hleib, sub_eq_add_neg, lie_skew (D X) Y]
      abel }
  exact ⟨derivation, hD, hDeig⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- In the original finite-dimensional Killing Lie algebra the logarithm
of the positive original automorphism is inner, with the claimed action
on every original eigenspace.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_inner_logarithm_of_positive_eigenbasis
    {L ι : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsKilling ℝ L] [Fintype ι]
    (T : L ≃ₗ⁅ℝ⁆ L) (b : Basis ι ℝ L) («λ» : ι → ℝ)
    (hpos : ∀ i, 0 < «λ» i) (heig : ∀ i, T (b i) = «λ» i • b i) :
    ∃ X : L, ∀ (μ : ℝ) (Y : L), T Y = μ • Y →
      ⁅X, Y⁆ = Real.log μ • Y := by
  obtain ⟨D, _, hD⟩ := exists_lieDerivation_logarithm_of_positive_eigenbasis
    T b «λ» hpos heig
  obtain ⟨X, hX⟩ := LieDerivation.IsKilling.exists_eq_ad D
  refine ⟨X, ?_⟩
  intro μ Y hY
  have hXY : ⁅X, Y⁆ = D Y := by
    have h := congrArg (fun f : LieDerivation ℝ L L ↦ f Y) hX
    change ((LieDerivation.ad ℝ L X : L →ₗ[ℝ] L) Y) = D Y at h
    rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply] at h
    exact h
  exact hXY.trans (hD μ Y hY)

end Langlands.RealCoveringGroups
