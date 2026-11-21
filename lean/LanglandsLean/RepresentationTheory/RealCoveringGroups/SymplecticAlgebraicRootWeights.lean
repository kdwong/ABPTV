import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticDiagonalTorusAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootVectors

/-! # Algebraic weights of the diagonal symplectic torus -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra Matrix WithConv
open Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.RealCoveringGroups

variable (r : ℕ)

local notation "ι" => Fin r ⊕ Fin r
local notation "M" A:arg => Matrix ι ι A
local notation "L" => Fin r → ℤ
local notation "H" => AddMonoidAlgebra ℝ L
local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" A:arg => Scheme.asOver (Spec (CommRingCat.of A)) S
local notation "G" => Grp.X (symplecticGroupScheme ℝ r)
local notation "j" => symplecticDiagonalTorusInclusion ℝ r
local notation "w" => symplecticDiagonalWeight r
local notation "sp" => LieAlgebra.Symplectic.sp (Fin r) ℝ

attribute [local instance] LieRing.ofAssociativeRing

private theorem difference_eq_of_symplecticMatrixRootVector_ne_zero
    {p q i k : ι} (hE : symplecticMatrixRootVector p q i k ≠ 0) :
    w i - w k = w p - w q := by
  funext t
  let h (u : Fin r) : ℝ := ((Pi.single u (1 : ℤ) : Fin r → ℤ) t : ℤ)
  have hw (u : ι) : symplecticDiagonalCoordinate h u = (w u t : ℝ) := by
    rcases u with u | u <;> simp [symplecticDiagonalCoordinate, symplecticDiagonalWeight, h]
  let f := symplecticDiagonalCoordinate h
  let E := symplecticMatrixRootVector p q
  have he := congrArg (fun X : M ℝ ↦ X i k) (lie_symplecticMatrixRootVector h p q)
  change ((diagonal f * E) - (E * diagonal f)) i k = (f p - f q) * E i k at he
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  have he' : (f i - f k) * E i k = (f p - f q) * E i k := calc
    _ = f i * E i k - E i k * f k := by ring
    _ = _ := he
  have hdiff := mul_right_cancel₀ hE he'
  change symplecticDiagonalCoordinate h i - symplecticDiagonalCoordinate h k =
    symplecticDiagonalCoordinate h p - symplecticDiagonalCoordinate h q at hdiff
  simp only [hw] at hdiff
  exact_mod_cast hdiff

set_option maxHeartbeats 1500000 in
/-- A Laurent monomial with nonzero exponent is an adjoint weight of the diagonal torus
on the symplectic tangent matrices exactly when its exponent is a
difference of the weights at two distinct positions.

Blueprint: unitary_shimura.symplectic_algebraic_root_weights
-/
theorem symplectic_monomial_adjoint_weight_iff (χ : L) (hχ : χ ≠ 0) :
    (∃ X : sp, X ≠ 0 ∧
      ∀ (A : Type) [CommRing A] [Algebra ℝ A] (e : H →ₐ[ℝ] A),
        let g : pt A ⟶ G := AlgebraicGeometry.Spec.mapMulEquiv (toConv e) ≫ (j).hom.hom
        let m := symplecticMatrixPointEquiv ℝ A r
        let Y := X.val.map (algebraMap ℝ A)
        (m g).val * Y * (m g⁻¹).val = e (AddMonoidAlgebra.single χ 1) • Y) ↔
    ∃ p q : ι, p ≠ q ∧ χ = w p - w q := by
  constructor
  · rintro ⟨X, hX, h⟩
    obtain ⟨p, q, hpq⟩ : ∃ p q, X.val p q ≠ 0 := by
      by_contra! hz
      apply hX
      apply Subtype.ext
      exact Matrix.ext hz
    let e : H →ₐ[ℝ] H := AlgHom.id ℝ H
    let z := algebraMap ℝ H (X.val p q)
    have hval := congrArg (fun Y : M H ↦ Y p q) (h H e)
    let g : pt H ⟶ G := AlgebraicGeometry.Spec.mapMulEquiv (toConv e) ≫ (j).hom.hom
    let m := symplecticMatrixPointEquiv ℝ H r
    change ((m g).val * (X.val.map (algebraMap ℝ H)) * (m g⁻¹).val) p q =
      e (AddMonoidAlgebra.single χ 1) * z at hval
    rw [symplecticDiagonalTorus_conj_entry ℝ H r e] at hval
    change AddMonoidAlgebra.single (w p - w q) 1 * z = AddMonoidAlgebra.single χ 1 * z at hval
    have hunit : IsUnit z := (isUnit_iff_ne_zero.mpr hpq).map (algebraMap ℝ H)
    rw [mul_comm _ z, mul_comm _ z] at hval
    have he : w p - w q = χ :=
      AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0)
        (hunit.mul_left_cancel hval)
    exact ⟨p, q, fun hpq' ↦ hχ (by rw [← he, hpq', sub_self]), he.symm⟩
  · rintro ⟨p, q, _, rfl⟩
    let X : sp := ⟨symplecticMatrixRootVector p q, symplecticMatrixRootVector_mem p q⟩
    refine ⟨X, ?_, ?_⟩
    · intro h
      have hz := congrArg (fun Y : sp ↦ Y.val p q) h
      exact one_ne_zero ((symplecticMatrixRootVector_apply p q).symm.trans hz)
    · intro A _ _ e
      dsimp only
      ext i k
      rw [symplecticDiagonalTorus_conj_entry ℝ A r e]
      change e (AddMonoidAlgebra.single (w i - w k) 1) *
        algebraMap ℝ A (symplecticMatrixRootVector p q i k) =
        e (AddMonoidAlgebra.single (w p - w q) 1) *
          algebraMap ℝ A (symplecticMatrixRootVector p q i k)
      by_cases hE : symplecticMatrixRootVector p q i k = 0
      · simp [hE]
      · rw [difference_eq_of_symplecticMatrixRootVector_ne_zero r hE]

end Langlands.RealCoveringGroups
