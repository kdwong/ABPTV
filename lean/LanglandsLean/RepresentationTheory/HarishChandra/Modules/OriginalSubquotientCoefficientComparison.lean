import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.UnitarySubquotients
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.SimpleCyclicCoefficientUniqueness

/-!
# Coefficient comparison on the original simple subquotients

The two actual original quotients retain their own original joint action
algebras. Surjective restriction to the same free algebra and equality of
their actual normalized cyclic coefficients construct an equivalence of
the original compact and Lie actions on those same quotient carriers.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-!
## A common free algebra for the two original sets of action generators

The existing free algebra on the disjoint union of the original compact
group and complex Lie algebra maps onto each original joint action algebra.
Restriction along that actual surjection retains every original module,
submodule and quotient. The original joint algebras are not redefined.
-/

section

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

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (π : Representation ℂ K W) (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W)

set_option backward.isDefEq.respectTransparency false in
/-- Intertwining the original compact and Lie generators intertwines
every element of the actual common free algebra on the original carriers.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem freeAlgebra_intertwining_of_original_generators
    (T : ρ.IntertwiningMap π)
    (hLie : ∀ (X : g) (x : V), T (σ X x) = τ X (T x)) :
    let q₁ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
    let q₂ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom π τ) (jointActionLieHom π τ))
    ∀ (r : FreeAlgebra ℂ (K ⊕ g)) (x : V), T (q₁ r • x) = q₂ r • T x := by
  dsimp only
  let q₁ := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
  let q₂ := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom π τ) (jointActionLieHom π τ))
  obtain ⟨_, hq₁K, hq₁L⟩ := freeAlgebra_original_jointAction_surjective ρ σ
  obtain ⟨_, hq₂K, hq₂L⟩ := freeAlgebra_original_jointAction_surjective π τ
  intro r
  induction r using FreeAlgebra.induction with
  | grade0 c =>
      intro x
      rw [AlgHom.commutes, AlgHom.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | grade1 i =>
      intro x
      cases i with
      | inl k =>
          rw [hq₁K, hq₂K]
          exact T.isIntertwining ρ π k x
      | inr X =>
          rw [hq₁L, hq₂L]
          exact hLie X x
  | mul a b ha hb =>
      intro x
      rw [map_mul, map_mul, mul_smul, mul_smul, ha, hb]
  | add a b ha hb =>
      intro x
      rw [map_add, map_add, add_smul, add_smul, map_add, ha, hb]

end

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (π : Representation ℂ K W) (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W)

attribute [local instance] jointActionSubmoduleAddCommGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- Equal normalized cyclic coefficients of the original simple
quotients construct an equivalence of their original compact and Lie
actions, carrying the prescribed vectors and preserving their functionals.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_original_subquotients_of_equal_cyclic_coefficients
    (P : Submodule (jointActionAlgebra ρ σ) V)
    (N : Submodule (jointActionAlgebra ρ σ) P)
    (S : Submodule (jointActionAlgebra π τ) W)
    (T : Submodule (jointActionAlgebra π τ) S)
    (hP : IsSimpleModule (jointActionAlgebra ρ σ) (P ⧸ N))
    (hS : IsSimpleModule (jointActionAlgebra π τ) (S ⧸ T))
    (v : P ⧸ N) (w : S ⧸ T)
    (lV : (P ⧸ N) →ₗ[ℂ] ℂ) (lW : (S ⧸ T) →ₗ[ℂ] ℂ)
    (hlV : lV v = 1) (hlW : lW w = 1) :
    let q₁ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
    let q₂ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom π τ) (jointActionLieHom π τ))
    (∀ r : FreeAlgebra ℂ (K ⊕ g), lV (q₁ r • v) = lW (q₂ r • w)) →
    ∃ e : Representation.Equiv
        (algebraActionRepresentation (jointActionCompactHom ρ σ) (P ⧸ N))
        (algebraActionRepresentation (jointActionCompactHom π τ) (S ⧸ T)),
      (∀ (X : g) (x : P ⧸ N),
        e (jointActionModuleLieHom ρ σ (P ⧸ N) X x) =
          jointActionModuleLieHom π τ (S ⧸ T) X (e x)) ∧
      e v = w ∧ ∀ x : P ⧸ N, lW (e x) = lV x := by
  dsimp only
  intro hcoeff
  let R := FreeAlgebra ℂ (K ⊕ g)
  let q₁ := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
  let q₂ := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom π τ) (jointActionLieHom π τ))
  obtain ⟨hq₁, hq₁K, hq₁L⟩ := freeAlgebra_original_jointAction_surjective ρ σ
  obtain ⟨hq₂, hq₂K, hq₂L⟩ := freeAlgebra_original_jointAction_surjective π τ
  let : Module R (P ⧸ N) := Module.compHom (P ⧸ N) q₁.toRingHom
  let : Module R (S ⧸ T) := Module.compHom (S ⧸ T) q₂.toRingHom
  let : IsScalarTower ℂ R (P ⧸ N) := ⟨fun c r x ↦ by
    change q₁ (c • r) • x = c • (q₁ r • x)
    rw [map_smul]
    exact smul_assoc c (q₁ r) x⟩
  let : IsScalarTower ℂ R (S ⧸ T) := ⟨fun c r x ↦ by
    change q₂ (c • r) • x = c • (q₂ r • x)
    rw [map_smul]
    exact smul_assoc c (q₂ r) x⟩
  let : IsSimpleModule R (P ⧸ N) :=
    (isSimpleModule_comp_surjective_algHom q₁ hq₁).mpr hP
  let : IsSimpleModule R (S ⧸ T) :=
    (isSimpleModule_comp_surjective_algHom q₂ hq₂).mpr hS
  have hc : ∀ r : R, lV (r • v) = lW (r • w) := hcoeff
  obtain ⟨E, ⟨hE, hEl⟩, _⟩ :=
    existsUnique_linearEquiv_of_equal_normalized_cyclic_coefficients v w lV lW hlV hlW hc
  have hEK (k : K) (x : P ⧸ N) :
      E (jointActionCompactHom ρ σ k • x) = jointActionCompactHom π τ k • E x := by
    have h := E.map_smul (FreeAlgebra.ι ℂ (Sum.inl k)) x
    change E (q₁ (FreeAlgebra.ι ℂ (Sum.inl k)) • x) =
      q₂ (FreeAlgebra.ι ℂ (Sum.inl k)) • E x at h
    rw [hq₁K, hq₂K] at h
    exact h
  have hEL (X : g) (x : P ⧸ N) :
      E (jointActionLieHom ρ σ X • x) = jointActionLieHom π τ X • E x := by
    have h := E.map_smul (FreeAlgebra.ι ℂ (Sum.inr X)) x
    change E (q₁ (FreeAlgebra.ι ℂ (Sum.inr X)) • x) =
      q₂ (FreeAlgebra.ι ℂ (Sum.inr X)) • E x at h
    rw [hq₁L, hq₂L] at h
    exact h
  let e : Representation.Equiv
      (algebraActionRepresentation (jointActionCompactHom ρ σ) (P ⧸ N))
      (algebraActionRepresentation (jointActionCompactHom π τ) (S ⧸ T)) :=
    .mk (E.restrictScalars ℂ) (fun k ↦ LinearMap.ext (hEK k))
  refine ⟨e, hEL, ?_, hEl⟩
  change E v = w
  have h := hE (1 : R)
  simpa only [one_smul] using h

end Langlands.RealCoveringGroups
