import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalJointActionFreeAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleCyclicCoefficientUniqueness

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

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (π : Representation ℂ K W) (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W)

local instance coefficientSourceSubmoduleAddCommGroup
    (P : Submodule (jointActionAlgebra ρ σ) V) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ σ) P
local instance coefficientTargetSubmoduleAddCommGroup
    (S : Submodule (jointActionAlgebra π τ) W) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra π τ) S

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
        e (jointActionLieRepresentation ρ σ (P ⧸ N) X x) =
          jointActionLieRepresentation π τ (S ⧸ T) X (e x)) ∧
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
