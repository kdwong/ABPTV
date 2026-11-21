import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticDiagonalTorus
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeTangentMatrices

/-! # The diagonal symplectic torus acting on infinitesimal matrices -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix WithConv
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.ClassicalAndExceptionalGroups

variable (K A : Type) [Field K] [CommRing A] [Algebra K A] (r : ℕ)

local notation "ι" => Fin r ⊕ Fin r
local notation "H" => AddMonoidAlgebra K (Fin r → ℤ)
local notation "S" => Spec (CommRingCat.of K)
local notation "pt" B:arg => Scheme.asOver (Spec (CommRingCat.of B)) S
local notation "D" => DualNumber A
local notation "G" => Grp.X (symplecticGroupScheme K r)
local notation "j" => symplecticDiagonalTorusInclusion K r
local notation "w" => symplecticDiagonalWeight r
local notation "constantLift" =>
  Scheme.Hom.asOver (Spec.map (CommRingCat.ofHom
    (AlgHom.toRingHom (TrivSqZeroExt.inlAlgHom K A A)))) S

/-- The matrix conjugation by a point of the diagonal symplectic torus acts
at each position by the difference of the two defining weights.

Blueprint: classical_and_exceptional_groups.symplectic_diagonal_torus_adjoint
-/
theorem symplecticDiagonalTorus_conj_entry
    (e : H →ₐ[K] A) (X : Matrix ι ι A) (p q : ι) :
    let g : pt A ⟶ G := AlgebraicGeometry.Spec.mapMulEquiv (toConv e) ≫ (j).hom.hom
    let m := symplecticMatrixPointEquiv K A r
    ((m g).val * X * (m g⁻¹).val) p q =
      e (AddMonoidAlgebra.single (w p - w q) 1) * X p q := by
  let g : pt A ⟶ G := AlgebraicGeometry.Spec.mapMulEquiv (toConv e) ≫ (j).hom.hom
  let m := symplecticMatrixPointEquiv K A r
  let a (p : ι) := e (AddMonoidAlgebra.single (w p) 1)
  let b (p : ι) := e (AddMonoidAlgebra.single (-w p) 1)
  have hg : (m g).val = diagonal a := by
    have h := symplecticDiagonalTorusInclusion_point_matrix K r A e
    change (m g).val = (symplecticUniversalDiagonal K r).map e at h
    simpa only [symplecticUniversalDiagonal, Matrix.diagonal_map (f := e) (map_zero e)] using h
  have hleft : diagonal b * (m g).val = 1 := by
    rw [hg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    change e (AddMonoidAlgebra.single (-w p) 1) * e (AddMonoidAlgebra.single (w p) 1) = 1
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, map_one]
  have hright : (m g).val * (m g⁻¹).val = 1 := by
    change (m g * m g⁻¹).val = (1 : Matrix.symplecticGroup (Fin r) A).val
    rw [← map_mul, mul_inv_cancel, map_one]
  have hgi : (m g⁻¹).val = diagonal b := calc
    _ = (diagonal b * (m g).val) * (m g⁻¹).val := by rw [hleft, one_mul]
    _ = _ := by rw [mul_assoc, hright, mul_one]
  change ((m g).val * X * (m g⁻¹).val) p q = _
  rw [hg, hgi, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [mul_right_comm (a p)]
  change (e (AddMonoidAlgebra.single (w p) 1) * e (AddMonoidAlgebra.single (-w q) 1)) *
    X p q = _
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, sub_eq_add_neg]

/-- The same weight difference gives the action on the indicated
infinitesimal coefficient of an actual point over the dual numbers.

Blueprint: classical_and_exceptional_groups.symplectic_diagonal_torus_adjoint
-/
theorem symplecticDiagonalTorus_conj_dualNumber_entry
    (e : H →ₐ[K] A) (x : pt D ⟶ G) (p q : ι) :
    let g : pt A ⟶ G := AlgebraicGeometry.Spec.mapMulEquiv (toConv e) ≫ (j).hom.hom
    let m := symplecticMatrixPointEquiv K D r
    let t := Matrix.dualNumberEquiv (R := A) (n := ι)
    (t (m ((constantLift ≫ g) * x * (constantLift ≫ g⁻¹))).val).snd p q =
      e (AddMonoidAlgebra.single (w p - w q) 1) * (t (m x).val).snd p q := by
  let g : pt A ⟶ G := AlgebraicGeometry.Spec.mapMulEquiv (toConv e) ≫ (j).hom.hom
  let m := symplecticMatrixPointEquiv K D r
  let t := Matrix.dualNumberEquiv (R := A) (n := ι)
  change (t (m ((constantLift ≫ g) * x * (constantLift ≫ g⁻¹))).val).snd p q = _
  rw [symplecticDualNumberPoint_conj_snd K A r g x]
  exact symplecticDiagonalTorus_conj_entry K A r e (t (m x).val).snd p q

end Langlands.ClassicalAndExceptionalGroups
