import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic

/-!
# Invariance under the exact original coroot reflection product

A parameter predicate invariant under each specified simple reflection
is invariant under its literal finite linear composition. The formula
for an original Cartan automorphism identifies that composition through
the same original full-Cartan coordinate equivalence. Substitution by
the inverse parameter map gives invariance under the inverse as well.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Invariance under each specified linear map composes along its
literal finite list, with the order of parameter pullbacks retained.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem parameter_predicate_invariant_linear_word
    {ι A : Type*} [AddCommGroup A] [Module ℝ A]
    (U : (A →ₗ[ℝ] ℂ) → Prop) (s : ι → A →ₗ[ℝ] A)
    (hs : ∀ (ν : A →ₗ[ℝ] ℂ) (i : ι), U ν ↔ U (ν.comp (s i)))
    (word : List ι) :
    let W := word.foldr (fun i f ↦ (s i).comp f) (LinearMap.id : A →ₗ[ℝ] A)
    ∀ ν : A →ₗ[ℝ] ℂ, U ν ↔ U (ν.comp W) := by
  induction word with
  | nil =>
    dsimp only [List.foldr_nil]
    intro ν
    rw [LinearMap.comp_id]
  | cons i word ih =>
    dsimp only [List.foldr_cons]
    intro ν
    exact (hs ν i).trans (by
      simpa only [LinearMap.comp_assoc] using ih (ν.comp (s i)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The original pointwise coroot-word formula identifies the exact
full-Cartan parameter map and its inverse, retaining the same original
coordinate equivalence and every central direction.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem parameter_predicate_invariant_original_coroot_word
    {ι V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup A] [Module ℝ A]
    (c : V ≃ₗ[ℝ] A) (α : ι → V →ₗ[ℝ] ℝ) (H : ι → V)
    (U : (A →ₗ[ℝ] ℂ) → Prop)
    (hU : ∀ (ν : A →ₗ[ℝ] ℂ) (i : ι),
      U ν ↔ U (ν - ν (c (H i)) • (Algebra.linearMap ℝ ℂ).comp
        ((α i).comp c.symm.toLinearMap)))
    (word : List ι) (w : V ≃ₗ[ℝ] V)
    (hw : ∀ X : V, w X = word.foldr (fun i Y ↦ Y - α i Y • H i) X) :
    let W := c.symm.trans (w.trans c)
    (∀ ν : A →ₗ[ℝ] ℂ, U ν ↔ U (ν.comp W.toLinearMap)) ∧
      ∀ ν : A →ₗ[ℝ] ℂ, U ν ↔ U (ν.comp W.symm.toLinearMap) := by
  dsimp only
  let sV : ι → V →ₗ[ℝ] V := fun i ↦ LinearMap.id - (α i).smulRight (H i)
  let sA : ι → A →ₗ[ℝ] A := fun i ↦
    c.toLinearMap.comp ((sV i).comp c.symm.toLinearMap)
  have hsA (ν : A →ₗ[ℝ] ℂ) (i : ι) :
      ν.comp (sA i) = ν - ν (c (H i)) • (Algebra.linearMap ℝ ℂ).comp
        ((α i).comp c.symm.toLinearMap) := by
    ext X
    change ν (c (c.symm X - α i (c.symm X) • H i)) =
      ν X - ν (c (H i)) • ((α i (c.symm X) : ℝ) : ℂ)
    rw [map_sub, map_smul, map_sub, map_smul, c.apply_symm_apply]
    change ν X - ((α i (c.symm X) : ℝ) : ℂ) * ν (c (H i)) =
      ν X - ν (c (H i)) * ((α i (c.symm X) : ℝ) : ℂ)
    rw [mul_comm]
  have hstep (ν : A →ₗ[ℝ] ℂ) (i : ι) : U ν ↔ U (ν.comp (sA i)) := by
    rw [hsA]
    exact hU ν i
  let W := c.symm.trans (w.trans c)
  let Q := word.foldr (fun i f ↦ (sA i).comp f) (LinearMap.id : A →ₗ[ℝ] A)
  have hfold (v : List ι) (X : V) :
      (v.foldr (fun i f ↦ (sA i).comp f) (LinearMap.id : A →ₗ[ℝ] A)) (c X) =
        c (v.foldr (fun i Y ↦ Y - α i Y • H i) X) := by
    induction v with
    | nil => rfl
    | cons i v ih =>
      simp only [List.foldr_cons, LinearMap.comp_apply, ih]
      change c (sV i (c.symm (c (_)))) = _
      rw [c.symm_apply_apply]
      rfl
  have hQ : Q = W.toLinearMap := by
    ext X
    obtain ⟨Y, rfl⟩ := c.surjective X
    rw [hfold, ← hw]
    change c (w Y) = c (w (c.symm (c Y)))
    rw [c.symm_apply_apply]
  have hforward (ν : A →ₗ[ℝ] ℂ) : U ν ↔ U (ν.comp W.toLinearMap) := by
    have h := parameter_predicate_invariant_linear_word U sA hstep word ν
    change U ν ↔ U (ν.comp Q) at h
    rwa [hQ] at h
  refine ⟨hforward, ?_⟩
  intro ν
  have h := hforward (ν.comp W.symm.toLinearMap)
  have hcancel : (ν.comp W.symm.toLinearMap).comp W.toLinearMap = ν := by
    ext X
    change ν (W.symm (W X)) = ν X
    rw [W.symm_apply_apply]
  rw [hcancel] at h
  exact h.symm

end Langlands.RealCoveringGroups
