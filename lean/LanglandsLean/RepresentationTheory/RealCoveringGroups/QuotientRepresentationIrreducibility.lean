import Mathlib.RepresentationTheory.Irreducible

/-! # Irreducibility under surjective pullback

Supporting quotient-group step for ABPTV Lemma 10.2.
-/

namespace Langlands.RealCoveringGroups

variable {k G Q V : Type*} [Field k] [Group G] [Group Q]
  [AddCommGroup V] [Module k V]
  (q : G →* Q) (hq : Function.Surjective q) (σ : Representation k Q V)

/-- Surjective pullback does not change the lattice of invariant subspaces.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def subrepresentationCompSurjectiveOrderIso :
    Subrepresentation σ ≃o Subrepresentation (σ.comp q) where
  toFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun g _ hv => S.apply_mem_toSubmodule (q g) hv }
  invFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun x _ hv => by
        obtain ⟨g, rfl⟩ := hq x
        exact S.apply_mem_toSubmodule g hv }
  left_inv S := by cases S; rfl
  right_inv S := by cases S; rfl
  map_rel_iff' := Iff.rfl

include hq in
/-- Irreducibility is unchanged when a representation is inflated from a quotient.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem irreducible_comp_surjective_iff :
    Representation.IsIrreducible (σ.comp q) ↔ Representation.IsIrreducible σ :=
  (subrepresentationCompSurjectiveOrderIso q hq σ).isSimpleOrder_iff.symm

end Langlands.RealCoveringGroups