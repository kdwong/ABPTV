import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianFiniteDual
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianHarishChandraModules

/-! # Sesquilinear forms and Hermitian duality of two modules -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C K V W g : Type*} [Group C] [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A duality with a second module on the given real compact and infinitesimal actions.

Blueprint: harish_chandra.hermitian_duality
-/
structure IsHermitianDuality (r : C →* K) (U : Set g)
    (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ End ℂ V)
    (τ : Representation ℂ K W) (d : g →ₗ⁅ℂ⁆ End ℂ W)
    (D : W ≃ₗ⋆[ℂ] (finitePart ρ.dual).toSubmodule) : Prop where
  compact : ∀ k w v, (D (τ (r k) w)).val (ρ (r k) v) = (D w).val v
  lie : ∀ X ∈ U, ∀ w v, (D (d X w)).val v + (D w).val (σ X v) = 0

/-- Invariance of a conjugate-first form, without any symmetry assumption.

Blueprint: harish_chandra.hermitian_duality
-/
structure IsInvariantSesquilinear (r : C →* K) (U : Set g)
    (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ End ℂ V)
    (B : V →ₗ⋆[ℂ] Dual ℂ V) : Prop where
  compact : ∀ k v w, B (ρ (r k) v) (ρ (r k) w) = B v w
  lie : ∀ X ∈ U, ∀ v w, B (σ X v) w + B v (σ X w) = 0

end Langlands.HarishChandra
