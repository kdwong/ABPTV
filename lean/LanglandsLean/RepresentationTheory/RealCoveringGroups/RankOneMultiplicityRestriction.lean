import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Restriction of compact Cartan multiplicity maps to a weight summand

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
For the finite compact Cartan group, an equivariant map on any invariant
subspace extends to the whole compact representation. Consequently a
pointwise scalar computation on restrictions applies to every element
of the multiplicity space of an absolute-weight summand.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Every equivariant map on a subrepresentation of a finite group extends equivariantly.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem exists_intertwiningMap_extension
    {C V W : Type*} [Group C] [Finite C] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (μ : Representation ℂ C V) (δ : Representation ℂ C W)
    (U : Subrepresentation μ) (φ : Representation.IntertwiningMap U.toRepresentation δ) :
    ∃ Φ : Representation.IntertwiningMap μ δ, ∀ u : U.toSubmodule, Φ u = φ u := by
  classical
  let : NeZero (Nat.card C : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := C)).ne'⟩
  obtain ⟨Q, hQ⟩ := exists_isCompl U
  have hc : IsCompl U.toSubmodule Q.toSubmodule := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · exact congrArg Subrepresentation.toSubmodule hQ.inf_eq_bot
    · exact congrArg Subrepresentation.toSubmodule hQ.sup_eq_top
  let p := U.toSubmodule.projectionOnto Q.toSubmodule hc
  have hp (u : U.toSubmodule) : p (u : V) = u :=
    U.toSubmodule.projectionOnto_apply_left hc u
  have hcomm (m : C) (v : V) : p (μ m v) = U.toRepresentation m (p v) := by
    have hv : v ∈ U.toSubmodule ⊔ Q.toSubmodule := by rw [hc.sup_eq_top]; trivial
    obtain ⟨u, hu, q, hq, he⟩ := Submodule.mem_sup.mp hv
    rw [← he, map_add, map_add, map_add]
    dsimp only [p]
    rw [Submodule.projectionOnto_apply_of_mem_left hc (U.apply_mem_toSubmodule m hu),
      Submodule.projectionOnto_apply_of_mem_right hc (Q.apply_mem_toSubmodule m hq),
      Submodule.projectionOnto_apply_of_mem_left hc hu,
      Submodule.projectionOnto_apply_of_mem_right hc hq]
    simp only [add_zero]
    rfl
  let P : Representation.IntertwiningMap μ U.toRepresentation :=
    ⟨p, fun m ↦ LinearMap.ext (hcomm m)⟩
  refine ⟨φ.comp P, fun u ↦ ?_⟩
  change φ (p (u : V)) = φ u
  rw [hp]

end Langlands.RealCoveringGroups
