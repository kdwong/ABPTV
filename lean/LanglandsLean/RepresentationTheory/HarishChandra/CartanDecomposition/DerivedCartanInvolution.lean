import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ReductiveRootNormalization

/-!
# Cartan involutions and the derived algebra

Home entry: `unitary_shimura.semisimple_root_normalization`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For a real Lie algebra with nondegenerate Killing form, positivity on the derived
algebra gives the Cartan-involution condition. -/
theorem isCartanInvolution_of_posDef_derived {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [IsKilling ℝ L] [HasCentralRadical ℝ L] (d : L ≃ₗ⁅ℝ⁆ L)
    (hinv : Function.Involutive d) (hpos : (cartanForm (derivedLieEquiv d)).toQuadraticMap.PosDef) :
    IsCartanInvolution d := by
  have htop := (isCompl_center_derivedSeries (K := ℝ) (L := L)).sup_eq_top
  rw [LieAlgebra.center_eq_bot, bot_sup_eq] at htop
  let D := derivedSeries ℝ L 1
  let e : D ≃ₗ⁅ℝ⁆ L := LieEquiv.ofBijective D.incl
    ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, by rw [show D = ⊤ from htop]; exact LieSubmodule.mem_top x⟩, rfl⟩⟩
  refine ⟨hinv, ?_⟩
  intro x hx
  let y := e.symm x
  have hy : y ≠ 0 := fun h ↦ hx (e.symm.injective (h.trans (e.symm.map_zero).symm))
  have hp := hpos y hy
  change 0 < -killingForm ℝ D y (derivedLieEquiv d y) at hp
  have he : e (derivedLieEquiv d y) = d (e y) := rfl
  rw [← LieAlgebra.killingForm_of_equiv_apply e, he, e.apply_symm_apply x] at hp
  exact hp


end Langlands.RealCoveringGroups
