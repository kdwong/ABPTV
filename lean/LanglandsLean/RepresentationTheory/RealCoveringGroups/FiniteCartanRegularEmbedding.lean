import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Equiv
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke

/-!
# Embedding the inducing types in the regular representation

The regular representation of the finite Cartan can serve as a single
inducing representation for the finite-length argument. Every irreducible
Cartan representation embeds into it.

Home node: `unitary_shimura.distinguished_factor`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Representation

/-- Every irreducible complex representation of a finite group embeds in
its left regular representation. -/
theorem exists_injective_intertwiner_into_leftRegular
    {M V : Type*} [Group M] [Finite M] [AddCommGroup V] [Module ℂ V]
    (δ : Representation ℂ M V) [Representation.IsIrreducible δ] :
    ∃ j : δ.IntertwiningMap (leftRegular ℂ M), Function.Injective j := by
  let : Nontrivial δ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) _
  let : Nontrivial V := inferInstanceAs (Nontrivial δ.asModule)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let q := (leftRegularMapEquiv δ).symm v
  have hq₀ : q ≠ 0 := by
    intro he
    apply hv
    rw [← (leftRegularMapEquiv δ).apply_symm_apply v]
    change (leftRegularMapEquiv δ) q = 0
    rw [he, map_zero]
  have hq : Function.Surjective q :=
    (Representation.IsIrreducible.surjective_or_eq_zero q).resolve_right hq₀
  let : NeZero (Nat.card M : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let e := IntertwiningMap.equivLinearMapAsModule (leftRegular ℂ M) δ
  obtain ⟨j, hj⟩ := IsSemisimpleModule.lifting_property (e q) hq
    (LinearMap.id : δ.asModule →ₗ[MonoidAlgebra ℂ M] δ.asModule)
  let j' := (IntertwiningMap.equivLinearMapAsModule δ (leftRegular ℂ M)).symm j
  refine ⟨j', Function.LeftInverse.injective (g := q) ?_⟩
  intro x
  exact DFunLike.congr_fun hj x

end Langlands.RealCoveringGroups
