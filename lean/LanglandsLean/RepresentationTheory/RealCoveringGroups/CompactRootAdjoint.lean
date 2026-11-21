import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import Mathlib.Algebra.Lie.Sl2

/-!
# Adjoint identities for compact root generators

Home entry: `unitary_shimura.compact_imaginary_root_reflections`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups


variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The compact generator of a root triple satisfies the quadratic and cubic adjoint identities on the Cartan subalgebra. -/
theorem compact_root_adjoint_on_cartan
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra] (β : b.root)
    (E F : L) (ht : IsSl2Triple ((IsKilling.coroot β.1 : b) : L) E F)
    (he : E ∈ rootSpace b (β.1 : b → ℂ))
    (hf : F ∈ rootSpace b (-(β.1 : b → ℂ))) :
    let U := (2⁻¹ : ℂ) • (E - F)
    ∀ h : b,
      ⁅U, ⁅U, (h : L)⁆⁆ = (-(2⁻¹ : ℂ) * β.1 h) •
        ((IsKilling.coroot β.1 : b) : L) ∧
      ⁅U, ⁅U, ⁅U, (h : L)⁆⁆⁆ = -⁅U, (h : L)⁆ := by
  intro U h
  let H : L := ((IsKilling.coroot β.1 : b) : L)
  let Y := E - F
  have hHE : ⁅H, E⁆ = (2 : ℂ) • E := ht.lie_h_e_smul ℂ
  have hHF : ⁅H, F⁆ = -((2 : ℂ) • F) := ht.lie_lie_smul_f ℂ
  have hhE : ⁅(h : L), E⁆ = β.1 h • E :=
    IsKilling.lie_eq_smul_of_mem_rootSpace he h
  have hhF : ⁅(h : L), F⁆ = -(β.1 h) • F := by
    simpa only [Pi.neg_apply, LieSubalgebra.coe_bracket_of_module] using
      IsKilling.lie_eq_smul_of_mem_rootSpace hf h
  have hYH : ⁅Y, H⁆ = (-2 : ℂ) • (E + F) := by
    dsimp only [Y]
    rw [sub_lie, ← lie_skew E H, ← lie_skew F H, hHE, hHF]
    module
  have hYsum : ⁅Y, E + F⁆ = (2 : ℂ) • H := by
    dsimp only [Y]
    rw [lie_add, sub_lie, sub_lie, lie_self, lie_self, ht.lie_e_f,
      ← lie_skew F E, ht.lie_e_f]
    module
  have hYh : ⁅Y, (h : L)⁆ = -(β.1 h) • (E + F) := by
    dsimp only [Y]
    rw [sub_lie, ← lie_skew E (h : L), ← lie_skew F (h : L), hhE, hhF]
    module
  have hYYh : ⁅Y, ⁅Y, (h : L)⁆⁆ = (-(2 : ℂ) * β.1 h) • H := by
    rw [hYh, lie_smul, hYsum, smul_smul]
    module
  have hYYYh : ⁅Y, ⁅Y, ⁅Y, (h : L)⁆⁆⁆ = (-4 : ℂ) • ⁅Y, (h : L)⁆ := by
    rw [hYYh, lie_smul, hYH, hYh, smul_smul, smul_smul]
    module
  constructor
  · change ⁅(2⁻¹ : ℂ) • Y, ⁅(2⁻¹ : ℂ) • Y, (h : L)⁆⁆ = _
    rw [smul_lie, smul_lie, lie_smul, hYYh]
    module
  · change ⁅(2⁻¹ : ℂ) • Y, ⁅(2⁻¹ : ℂ) • Y, ⁅(2⁻¹ : ℂ) • Y, (h : L)⁆⁆⁆ = _
    rw [smul_lie, smul_lie, lie_smul, smul_lie, lie_smul, lie_smul, hYYYh]
    module

end Langlands.RealCoveringGroups
