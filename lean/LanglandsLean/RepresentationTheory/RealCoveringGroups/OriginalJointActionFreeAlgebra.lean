import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import Mathlib.Algebra.FreeAlgebra

/-!
# A common free algebra for the two original sets of action generators

The existing free algebra on the disjoint union of the original compact
group and complex Lie algebra maps onto each original joint action algebra.
Restriction along that actual surjection retains every original module,
submodule and quotient. The original joint algebras are not redefined.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The literal free-algebra lift of the two original kinds of action
generators is surjective onto the original joint action algebra.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem freeAlgebra_original_jointAction_surjective
    {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    let q := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
    Function.Surjective q ∧
      (∀ k : K, q (FreeAlgebra.ι ℂ (Sum.inl k)) = jointActionCompactHom ρ σ k) ∧
      ∀ X : g, q (FreeAlgebra.ι ℂ (Sum.inr X)) = jointActionLieHom ρ σ X := by
  dsimp only
  let A := jointActionAlgebra ρ σ
  let q := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
  have hK (k : K) : q (FreeAlgebra.ι ℂ (Sum.inl k)) = jointActionCompactHom ρ σ k :=
    FreeAlgebra.lift_ι_apply _ _
  have hL (X : g) : q (FreeAlgebra.ι ℂ (Sum.inr X)) = jointActionLieHom ρ σ X :=
    FreeAlgebra.lift_ι_apply _ _
  have hgen : A ≤ (A.val.comp q).range := by
    apply Algebra.adjoin_le
    rintro b (⟨k, rfl⟩ | ⟨X, rfl⟩)
    · refine ⟨FreeAlgebra.ι ℂ (Sum.inl k), ?_⟩
      change (q (FreeAlgebra.ι ℂ (Sum.inl k)) : Module.End ℂ V) = ρ k
      rw [hK]
      rfl
    · refine ⟨FreeAlgebra.ι ℂ (Sum.inr X), ?_⟩
      change (q (FreeAlgebra.ι ℂ (Sum.inr X)) : Module.End ℂ V) = σ X
      rw [hL]
      rfl
  refine ⟨?_, hK, hL⟩
  intro a
  obtain ⟨r, hr⟩ := hgen a.property
  exact ⟨r, Subtype.ext hr⟩

set_option backward.isDefEq.respectTransparency false in
/-- Surjective restriction to the actual common acting algebra preserves
simplicity on the same original module carrier and complex scalar action.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isSimpleModule_comp_surjective_algHom
    {R A W : Type*} [Ring R] [Ring A] [Algebra ℂ R] [Algebra ℂ A]
    [AddCommGroup W] [Module ℂ W] [Module A W] [IsScalarTower ℂ A W]
    (q : R →ₐ[ℂ] A) (hq : Function.Surjective q) :
    let : Module R W := Module.compHom W q.toRingHom
    IsSimpleModule R W ↔ IsSimpleModule A W := by
  dsimp only
  let : Module R W := Module.compHom W q.toRingHom
  let : RingHomSurjective q.toRingHom := ⟨hq⟩
  let e : W →ₛₗ[q.toRingHom] W := {
    toFun := id
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact LinearMap.isSimpleModule_iff_of_bijective e Function.bijective_id


set_option backward.isDefEq.respectTransparency false in
/-- The actual free generator lift acts on the original carrier exactly
as the direct lift of the original compact and Lie operators.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem freeAlgebra_original_jointAction_apply
    {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    let q := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
    ∀ (r : FreeAlgebra ℂ (K ⊕ g)) (v : V), q r • v =
      FreeAlgebra.lift ℂ (Sum.elim (fun k ↦ ρ k) (fun X ↦ σ X)) r v := by
  dsimp only
  let q := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
  have heq : (jointActionAlgebra ρ σ).val.comp q =
      FreeAlgebra.lift ℂ (Sum.elim (fun k ↦ ρ k) (fun X ↦ σ X)) := by
    apply FreeAlgebra.hom_ext
    funext i
    cases i with
    | inl k =>
        simp only [Function.comp_apply, AlgHom.comp_apply, q,
          FreeAlgebra.lift_ι_apply, Sum.elim_inl]
        rfl
    | inr X =>
        simp only [Function.comp_apply, AlgHom.comp_apply, q,
          FreeAlgebra.lift_ι_apply, Sum.elim_inr]
        rfl
  intro r v
  exact congrArg (fun T : Module.End ℂ V ↦ T v) (DFunLike.congr_fun heq r)

end Langlands.RealCoveringGroups
