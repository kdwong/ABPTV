import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Data.Real.Basic

/-!
# The full centre and derived span under the original Lie equivalence

The actual centre-plus-derived decomposition is pulled back without
removing any central direction. Home node:
`unitary_shimura.linear_pseudospherical_criteria`.
-/

namespace Langlands.RealCoveringGroups

/-- Surjectivity makes the image of an original central element central.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem mem_center_of_surjective_lieHom
    {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
    (r : L →ₗ⁅ℝ⁆ L') (hr : Function.Surjective r)
    (Z : L) (hZ : Z ∈ LieAlgebra.center ℝ L) : r Z ∈ LieAlgebra.center ℝ L' := by
  apply (LieModule.mem_maxTrivSubmodule ℝ L' L' (r Z)).mpr
  intro Y
  obtain ⟨X, rfl⟩ := hr Y
  rw [← r.map_lie, (LieModule.mem_maxTrivSubmodule ℝ L L Z).mp hZ X, map_zero]

/-- The full original centre-plus-derived equality is preserved by the
actual Lie equivalence, including nonzero split central directions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem center_sup_derived_toSubmodule_eq_top_of_lieEquiv
    {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
    (r : L ≃ₗ⁅ℝ⁆ L')
    (hsum : (LieAlgebra.center ℝ L').toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ L' 1).toSubmodule = ⊤) :
    (LieAlgebra.center ℝ L).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = ⊤ := by
  apply top_unique
  intro X _
  have hX : r X ∈ (LieAlgebra.center ℝ L').toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ L' 1).toSubmodule := hsum.symm ▸ Submodule.mem_top
  obtain ⟨Z, hZ, D, hD, hZD⟩ := Submodule.mem_sup.mp hX
  apply Submodule.mem_sup.mpr
  refine ⟨r.symm Z, mem_center_of_surjective_lieHom r.symm.toLieHom r.symm.surjective Z hZ,
    r.symm D, ?_, ?_⟩
  · exact (LieIdeal.derivedSeries_map_le (f := r.symm.toLieHom) 1) (LieIdeal.mem_map hD)
  · have h := congrArg r.symm hZD
    simpa only [map_add, LieEquiv.symm_apply_apply] using h

end Langlands.RealCoveringGroups
