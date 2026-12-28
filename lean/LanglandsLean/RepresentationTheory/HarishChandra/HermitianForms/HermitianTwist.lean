import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDuality
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.DualEvaluation

/-! # Hermitian duality and the normalized infinitesimal character -/

noncomputable section

open Langlands.RealCoveringGroups Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C K V W g : Type*} [Group C] [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {r : C →* K} {U : Set g} {G : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {τ : Representation ℂ K W} {d : g →ₗ⁅ℂ⁆ End ℂ W}
  {D : W ≃ₗ⋆[ℂ] (finitePart ρ.dual).toSubmodule}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Parabolic LieAlgebra
open scoped ComplexConjugate

variable {P : HarishChandraPair K g} (h : IsHermitianDuality r U ρ σ τ d D)
include h

/-- Equivariance for the compact real form.

Blueprint: harish_chandra.hermitian_twist
-/
theorem IsHermitianDuality.compact_action (k : C) (v : W) :
    D (τ (r k) v) = dual ρ (r k) (D v) := by
  refine Subtype.ext (LinearMap.ext fun w ↦ ?_)
  have he := h.compact k v (ρ (r k)⁻¹ w)
  rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at he
  exact he

/-- The real Lie action on the restricted dual.

Blueprint: harish_chandra.hermitian_twist
-/
theorem IsHermitianDuality.lie_action (hρ : IsGKModule P ρ σ) {X} (hx : X ∈ U) (v : W) :
    D (d X v) = dualLie hρ X (D v) := by
  refine Subtype.ext (LinearMap.ext fun w ↦ ?_)
  exact eq_neg_of_add_eq_zero_left (h.lie X hx v w)

/-- The half-density is unchanged on real parabolic directions.

Blueprint: harish_chandra.hermitian_twist
-/
theorem IsHermitianDuality.twisted_action (hρ : IsGKModule P ρ σ)
    {p : Type*} [LieRing p] [LieAlgebra ℂ p] (a : p →ₗ⁅ℂ⁆ g) (η ν : LieCharacter ℂ g)
    {X : p} (hx : a X ∈ U) (hr : conj (halfTrace a X) = halfTrace a X)
    (he : conj (η (a X)) = -ν (a X)) (v : W) :
    D (action a η d X v) = action a (dualCharacter ν) (dualLie hρ) X (D v) := by
  change D (d (a X) v + (η (a X) + halfTrace a X) • v) =
    dualLie hρ (a X) (D v) + (-ν (a X) + halfTrace a X) • D v
  rw [map_add,h.lie_action hρ hx,map_smulₛₗ,map_add,he,hr]

end Langlands.HarishChandra
