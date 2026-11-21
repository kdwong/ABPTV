import Mathlib.RingTheory.Etale.Kaehler

/-! # Étaleness detected by absolute differentials -/

namespace Langlands.AlgebraicGeometry

open Algebra

/-- A formally smooth algebra over the base is formally étale over an
intermediate algebra if the comparison of absolute differentials is
bijective.

Blueprint: affine_group_schemes.affine_etale_differentials
-/
theorem formallyEtale_of_bijective_mapBaseChange
    (k A B : Type*) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [FormallySmooth k B]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange k A B)) :
    FormallyEtale A B := by
  constructor
  · apply (subsingleton_iff_forall_eq 0).mpr
    intro x
    obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective k A B x
    exact (KaehlerDifferential.exact_mapBaseChange_map k A B y).mpr (h.surjective y)
  · apply (subsingleton_iff_forall_eq 0).mpr
    intro x
    have hx : H1Cotangent.δ k A B x = 0 := h.injective (by
      rw [map_zero]
      exact (H1Cotangent.exact_δ_mapBaseChange k A B _).mpr ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := (H1Cotangent.exact_map_δ k A B x).mp hx
    rw [Subsingleton.elim y 0, map_zero]

end Langlands.AlgebraicGeometry
