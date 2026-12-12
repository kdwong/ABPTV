import Mathlib.RepresentationTheory.Coinduced
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Coset coordinates of the original equivariant-function coinduction

The carrier is the existing `Representation.coindV`. Evaluation at the
inverse chosen representative of each original left coset is a linear
equivalence with functions on the original coset space. Its inverse is
proved from the original inducing covariance, without redefining induction.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The existing coinduced functions are recovered from their actual
values at inverse representatives of the original left cosets.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_coinduced_inverse_coset_coordinates
    {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    (H : Subgroup G) (τ : Representation ℂ H W) :
    ∃ e : Representation.coindV H.subtype τ ≃ₗ[ℂ] (G ⧸ H → W),
      ∀ (f : Representation.coindV H.subtype τ) (q : G ⧸ H),
        e f q = f.val q.out⁻¹ := by
  classical
  let Q := G ⧸ H
  let ci : G → Q := fun g ↦ QuotientGroup.mk g⁻¹
  have hγmem (g : G) : g * (ci g).out ∈ H := by
    have hrel : QuotientGroup.leftRel H (ci g).out g⁻¹ :=
      Quotient.exact (Quotient.out_eq (ci g))
    have hm : (ci g).out⁻¹ * g⁻¹ ∈ H := QuotientGroup.leftRel_apply.mp hrel
    simpa only [mul_inv_rev, inv_inv] using H.inv_mem hm
  let γ : G → H := fun g ↦ ⟨g * (ci g).out, hγmem g⟩
  have hci (h : H) (g : G) : ci ((h : G) * g) = ci g := by
    apply Quotient.sound
    apply QuotientGroup.leftRel_apply.mpr
    change (((h : G) * g)⁻¹)⁻¹ * g⁻¹ ∈ H
    simpa only [inv_inv, mul_assoc, mul_inv_cancel, mul_one] using h.property
  have hγ (h : H) (g : G) : γ ((h : G) * g) = h * γ g := by
    apply Subtype.ext
    change ((h : G) * g) * (ci ((h : G) * g)).out =
      (h : G) * (g * (ci g).out)
    rw [hci, mul_assoc]
  let e : Representation.coindV H.subtype τ ≃ₗ[ℂ] (Q → W) := {
    toFun := fun f q ↦ f.val q.out⁻¹
    invFun := fun w ↦ ⟨fun g ↦ τ (γ g) (w (ci g)), by
      intro h g
      change τ (γ ((h : G) * g)) (w (ci ((h : G) * g))) = τ h (τ (γ g) (w (ci g)))
      rw [hci, hγ, map_mul, Module.End.mul_apply]⟩
    left_inv := fun f ↦ by
      apply Subtype.ext
      funext g
      change τ (γ g) (f.val (ci g).out⁻¹) = f.val g
      have h := f.property (γ g) (ci g).out⁻¹
      change f.val ((g * (ci g).out) * (ci g).out⁻¹) = _ at h
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using h.symm
    right_inv := fun w ↦ by
      funext q
      have hq : ci q.out⁻¹ = q := by
        change (QuotientGroup.mk (q.out⁻¹)⁻¹ : Q) = q
        rw [inv_inv]
        exact Quotient.out_eq q
      have hγq : γ q.out⁻¹ = 1 := by
        apply Subtype.ext
        change q.out⁻¹ * (ci q.out⁻¹).out = 1
        rw [hq, inv_mul_cancel]
      change τ (γ q.out⁻¹) (w (ci q.out⁻¹)) = w q
      rw [hq, hγq, map_one, Module.End.one_apply]
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact ⟨e, fun _ _ ↦ rfl⟩

end Langlands.RealCoveringGroups
