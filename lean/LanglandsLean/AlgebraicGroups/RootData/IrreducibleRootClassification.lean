import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification

/-!
# The existing classification on the original root pairing

Home node: root_data.irreducible_root_system_classification.
This file applies the existing Tau Ceti classification to the original
root pairing. No replacement type predicate or coordinate realization is
assumed. The selected external sources retain their original provenance.
Draft: compatibility adaptation and verification are deferred.
-/

noncomputable section

namespace Langlands.RootData

variable {ι R M N : Type*} [Finite ι] [Nonempty ι]
  [CommRing R] [IsDomain R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- The original finite irreducible root pairing has a unique valid
Dynkin type, through the Cartan matrix of its actual prescribed base.

Blueprint: root_data.irreducible_root_system_classification
-/
theorem exists_unique_valid_dynkinType (Δ : P.Base) :
    ∃! t : TauCeti.DynkinType, t.Valid ∧ TauCeti.HasCartanType P Δ t :=
  TauCeti.existsUnique_dynkinType Δ

/-- The type read from the original root system is independent of its
base, so selecting a compatible base does not change the component type.

Blueprint: root_data.irreducible_root_system_classification
-/
theorem classifiedDynkinType_eq_of_base (Δ Δ' : P.Base) :
    TauCeti.classifiedDynkinType Δ = TauCeti.classifiedDynkinType Δ' :=
  Δ.classifiedDynkinType_eq_classifiedDynkinType Δ'

/-- Equivalence of the original root pairings preserves the component
type and the actual transported base.

Blueprint: root_data.irreducible_root_system_classification
-/
theorem classifiedDynkinType_map
    {ι' M' N' : Type*} [Finite ι'] [Nonempty ι']
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    (Q : RootPairing ι' R M' N')
    [Q.IsRootSystem] [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible]
    (e : P.Equiv Q) (Δ : P.Base) :
    TauCeti.classifiedDynkinType (Δ.map e) = TauCeti.classifiedDynkinType Δ :=
  e.classifiedDynkinType_map Δ

end Langlands.RootData
