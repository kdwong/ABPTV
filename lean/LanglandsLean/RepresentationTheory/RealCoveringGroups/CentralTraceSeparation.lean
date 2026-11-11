import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Real trace functionals and all central directions

Linear functionals vanishing on the derived ideal factor through a real
family which vanishes there and separates the entire centre.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- A linear map vanishing on one summand and separating the other has
the first summand as its exact kernel.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem ker_eq_of_vanishes_on_complement_and_separates
    {L F : Type*} [AddCommGroup L] [Module ℝ L] [AddCommGroup F] [Module ℝ F]
    (Z D : Submodule ℝ L) (hsum : Z ⊔ D = ⊤) (T : L →ₗ[ℝ] F)
    (hD : D ≤ T.ker) (hZ : ∀ X ∈ Z, T X = 0 → X = 0) : T.ker = D := by
  apply le_antisymm _ hD
  intro X hX
  have hsup : X ∈ Z ⊔ D := hsum.symm ▸ Submodule.mem_top
  obtain ⟨z, hz, d, hd, hzd⟩ := Submodule.mem_sup.mp hsup
  have hdz : T d = 0 := hD hd
  have hzz : T z = 0 := by
    have hh : T (z + d) = 0 := by rw [hzd]; exact hX
    simpa only [map_add, hdz, add_zero] using hh
  have hz0 := hZ z hz hzz
  rw [hz0, zero_add] at hzd
  exact hzd ▸ hd

set_option backward.isDefEq.respectTransparency false in
/-- A linear functional whose kernel contains the original family kernel
is a linear functional of that family, on the full original space.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_linearMap_comp_eq_of_ker_le
    {L F W : Type*} [AddCommGroup L] [Module ℝ L]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup W] [Module ℝ W]
    (T : L →ₗ[ℝ] F) (f : L →ₗ[ℝ] W) (hker : T.ker ≤ f.ker) :
    ∃ Λ : F →ₗ[ℝ] W, Λ.comp T = f := by
  let fQ : L ⧸ T.ker →ₗ[ℝ] W := T.ker.liftQ f hker
  let fR : T.range →ₗ[ℝ] W := fQ.comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨Λ, hΛ⟩ := fR.exists_extend
  refine ⟨Λ, ?_⟩
  ext X
  have hX := congrArg (fun U : T.range →ₗ[ℝ] W ↦ U (T.rangeRestrict X)) hΛ
  change Λ (T X) = fQ (T.quotKerEquivRange.symm (T.rangeRestrict X)) at hX
  have hq : T.quotKerEquivRange.symm (T.rangeRestrict X) = T.ker.mkQ X := by
    apply T.quotKerEquivRange.injective
    simp only [LinearEquiv.apply_symm_apply]
    rfl
  rw [hq] at hX
  exact hX

end Langlands.RealCoveringGroups
