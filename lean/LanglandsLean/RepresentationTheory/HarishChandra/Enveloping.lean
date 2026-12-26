import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-! # Intertwining actions of an enveloping algebra -/

namespace Langlands.HarishChandra

open UniversalEnvelopingAlgebra

/-- A linear map intertwines two actions of the enveloping algebra as soon
as it intertwines the actions of the Lie generators.

Blueprint: harish_chandra.pair_category
-/
theorem intertwines_of_generators {R g V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (α : UniversalEnvelopingAlgebra R g →ₐ[R] Module.End R V)
    (β : UniversalEnvelopingAlgebra R g →ₐ[R] Module.End R W) (f : V →ₗ[R] W)
    (h : ∀ X x, f (α (ι R X) x) = β (ι R X) (f x)) (u : UniversalEnvelopingAlgebra R g) (x : V) :
    f (α u x) = β u (f x) := by
  let := Module.compHom V α.toRingHom
  let := Module.compHom W β.toRingHom
  have : IsScalarTower R (UniversalEnvelopingAlgebra R g) V :=
    ⟨fun c a v ↦ LinearMap.congr_fun (map_smul α c a) v⟩
  have : IsScalarTower R (UniversalEnvelopingAlgebra R g) W :=
    ⟨fun c a w ↦ LinearMap.congr_fun (map_smul β c a) w⟩
  exact TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul f h u x

end Langlands.HarishChandra
