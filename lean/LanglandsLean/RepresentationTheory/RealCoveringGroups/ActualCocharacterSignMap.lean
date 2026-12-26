import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints

/-! # Sign evaluation of actual cocharacter lattice maps

Evaluation at minus one uses actual algebraic cocharacters. No root-datum
realization of the target torus and no compact-coordinate equivalence is assumed.
Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "pt" => specOver ℝ ℝ

set_option backward.isDefEq.respectTransparency false in
/-- Actual cocharacter evaluation at minus one is a group homomorphism. -/
def actualCocharacterSignHom {L : Type*} [AddCommGroup L]
    (U : Grp (Over (Spec R))) [IsCommMonObj U.X]
    (κ : L →ₗ[ℤ] Additive (𝔾ₘ R ⟶ U)) : Multiplicative L →* (pt ⟶ U.X) where
  toFun x := cocharacterRealMap (κ x.toAdd).toMul (-1)
  map_one' := by
    change gmRealPoint (-1) ≫ ((κ 0).toMul).hom.hom = 1
    rw [map_zero]
    change gmRealPoint (-1) ≫ 1 = 1
    rw [MonObj.comp_one]
  map_mul' x y := by
    change gmRealPoint (-1) ≫ ((κ (x.toAdd + y.toAdd)).toMul).hom.hom = _
    rw [map_add]
    change gmRealPoint (-1) ≫
      ((κ x.toAdd).toMul.hom.hom * (κ y.toAdd).toMul.hom.hom) = _
    rw [MonObj.comp_mul]
    rfl

end Langlands.RealCoveringGroups
