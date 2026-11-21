import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedSplitLinearGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints

/-!
# Characters determined by cocharacter pairings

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


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A character in a split real root datum is determined by its pairings with all cocharacters. -/
theorem SplitRealRootDatum.character_eq_of_pairing (d : SplitRealRootDatum D G T)
    (χ : CharacterGroup R (Torus T)) (x : X)
    (h : ∀ y, (d.cocharacter y).hom.hom ≫ χ.hom.hom =
      (𝟙 (multiplicativeGroup R)) ^ D.toLinearMap x y) : χ = d.character x := by
  obtain ⟨x', rfl⟩ := d.character.surjective χ
  congr 1
  apply D.toPerfPair.injective
  apply LinearMap.ext
  intro y
  change D.toLinearMap x' y = D.toLinearMap x y
  let u : ℝˣ := Units.mk0 2 (by norm_num)
  have hp := characterRealUnit_cocharacterRealMap_of_eq_zpow
    (d.character x') (d.cocharacter y) _ (d.pairing x' y) u
  have hq := characterRealUnit_cocharacterRealMap_of_eq_zpow
    (d.character x') (d.cocharacter y) _ (h y) u
  apply zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hv := congrArg (fun v : ℝˣ ↦ (v : ℝ)) (hp.symm.trans hq)
  simpa [Units.val_zpow_eq_zpow_val, u] using hv

end Langlands.RealCoveringGroups
