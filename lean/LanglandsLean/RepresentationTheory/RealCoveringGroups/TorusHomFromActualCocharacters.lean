import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedSplitLinearGroup

/-! # Torus homomorphisms from actual target cocharacters

A source root-datum realization supplies dual coordinates. The target needs only
commutative multiplication, not a root-datum realization. `Additive` expresses
the usual additive law on cocharacters, namely pointwise multiplication.
Home entry: `unitary_shimura.associated_linear_group`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Module
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "Torus" T:arg => Subobject.underlying.obj T

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : RootDatum I X Y} {G : Grp (Over S)} {T : Subobject G}

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A linear map to actual target cocharacters is induced by a genuine algebraic
homomorphism. No realization of target roots or coroots is assumed. -/
theorem SplitRealRootDatum.exists_torusHom_of_actualCocharacters
    [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (d : SplitRealRootDatum D G T) (U : Grp (Over S)) [IsCommMonObj U.X]
    (k : Y →ₗ[ℤ] Additive (𝔾ₘ R ⟶ U)) :
    ∃ f : Torus T ⟶ U, ∀ y, d.cocharacter y ≫ f = (k y).toMul := by
  classical
  let b := Module.Free.chooseBasis ℤ Y
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ Y)
  let χ j := d.character (D.toPerfPair.symm (b.coord j))
  let f j := χ j ≫ (k (b j)).toMul
  refine ⟨∏ j, f j, fun y ↦ ?_⟩
  apply Grp.hom_ext
  let evaluate : (Torus T ⟶ U) →* (multiplicativeGroup R ⟶ U.X) := {
    toFun := fun g ↦ (d.cocharacter y).hom.hom ≫ g.hom.hom
    map_one' := by change (d.cocharacter y).hom.hom ≫ 1 = 1; rw [MonObj.comp_one]
    map_mul' := fun g h ↦ by
      change (d.cocharacter y).hom.hom ≫ (g.hom.hom * h.hom.hom) = _
      rw [MonObj.comp_mul] }
  change evaluate (∏ j, f j) = ((k y).toMul).hom.hom
  rw [map_prod]
  have hterm (j : Module.Free.ChooseBasisIndex ℤ Y) :
      evaluate (f j) = ((k (b j)).toMul).hom.hom ^ b.coord j y := by
    change (d.cocharacter y).hom.hom ≫ ((χ j).hom.hom ≫
      ((k (b j)).toMul).hom.hom) = _
    rw [← Category.assoc, d.pairing]
    have hcoord : D.toLinearMap (D.toPerfPair.symm (b.coord j)) = b.coord j :=
      D.toPerfPair.apply_symm_apply _
    rw [hcoord, GrpObj.zpow_comp]
    exact congrArg (fun v : multiplicativeGroup R ⟶ U.X ↦ v ^ b.coord j y)
      (Category.id_comp ((k (b j)).toMul.hom.hom))
  simp_rw [hterm]
  have hk : (∑ j, b.coord j y • k (b j)) = k y := by
    calc
      _ = k (∑ j, b.coord j y • b j) := by simp only [map_sum, map_smul]
      _ = k y := by rw [show (∑ j, b.coord j y • b j) = y from b.sum_repr y]
  have hh : (∏ j, (k (b j)).toMul ^ b.coord j y) = (k y).toMul := by
    simpa using congrArg Additive.toMul hk
  let forget : (𝔾ₘ R ⟶ U) →* (multiplicativeGroup R ⟶ U.X) := {
    toFun := fun g ↦ g.hom.hom
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }
  have hforget := congrArg forget hh
  simp only [map_prod, map_zpow] at hforget
  exact hforget

end Langlands.RealCoveringGroups

