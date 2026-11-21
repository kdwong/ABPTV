import Mathlib.Algebra.Lie.Normalizer
import Mathlib.Algebra.Lie.Prod

/-! # The normalizer of the graph of a Lie algebra isomorphism -/

namespace Langlands.ReductiveGroups

open LieAlgebra LieModule

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing M] [LieAlgebra R M]

/-- The graph of a Lie algebra isomorphism to a centerless Lie algebra is
self-normalizing in the direct product.

Blueprint: reductive_groups.lie_equivalence_graph_normalizer
-/
theorem normalizer_graph_lieEquiv (e : L ≃ₗ⁅R⁆ M) (hM : center R M = ⊥) :
    ((LieHom.id : L →ₗ⁅R⁆ L).prod e.toLieHom).range.normalizer =
      ((LieHom.id : L →ₗ⁅R⁆ L).prod e.toLieHom).range := by
  let f := (LieHom.id : L →ₗ⁅R⁆ L).prod e.toLieHom
  change f.range.normalizer = f.range
  have hmem (x : L) (y : M) : (x, y) ∈ f.range ↔ y = e x := by
    constructor
    · intro h
      obtain ⟨z, hz⟩ := (f.mem_range (x, y)).mp h
      change (z, e z) = (x, y) at hz
      have hzx : z = x := congrArg Prod.fst hz
      subst z
      exact (congrArg Prod.snd hz).symm
    · rintro rfl
      exact f.mem_range_self x
  apply le_antisymm _ f.range.le_normalizer
  rintro ⟨x, y⟩ h
  apply (hmem x y).mpr
  have hc : y - e x ∈ center R M := by
    apply (mem_maxTrivSubmodule R M M _).mpr
    intro w
    obtain ⟨z, rfl⟩ := e.surjective w
    change ⁅e z, y - e x⁆ = 0
    have hz := (f.range.mem_normalizer_iff' (x, y)).mp h (z, e z) ((hmem z (e z)).mpr rfl)
    change (⁅z, x⁆, ⁅e z, y⁆) ∈ f.range at hz
    have hbr := (hmem _ _).mp hz
    rw [lie_sub, hbr, e.map_lie, sub_self]
  rw [hM] at hc
  exact sub_eq_zero.mp (show y - e x = 0 from hc)

end Langlands.ReductiveGroups
