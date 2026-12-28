import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.InnerGroup

/-! # Inner automorphisms and the centre of the enveloping algebra -/

noncomputable section

open LieAlgebra Module UniversalEnvelopingAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s : Type*} [LieRing s] [LieAlgebra ℂ s]

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "U" => UniversalEnvelopingAlgebra ℂ s

/-- An ad-nilpotent exponential preserves the Lie bracket.

Blueprint: harish_chandra.inner_group_centre
-/
theorem nilpotent_ad_bracket [Module ℚ s] (X : s) (hx : IsNilpotent (ad ℂ s X)) (Y Z : s) :
    IsNilpotent.exp (ad ℂ s X) ⁅Y,Z⁆ =
      ⁅IsNilpotent.exp (ad ℂ s X) Y,IsNilpotent.exp (ad ℂ s X) Z⁆ := by
  let _ := LieRing.toNonUnitalNonAssocRing s
  have : SMulCommClass ℂ s s := LieAlgebra.smulCommClass ℂ s
  have : IsScalarTower ℂ s s := LieAlgebra.isScalarTower ℂ s
  refine End.exp_mul_of_derivation ℂ s (ad ℂ s X) ?_ hx Y Z
  intro V W
  change ⁅X,⁅V,W⁆⁆ = ⁅V,⁅X,W⁆⁆ + ⁅⁅X,V⁆,W⁆
  rw [leibniz_lie,add_comm]

/-- Extension to the enveloping algebra respects composition.

Blueprint: harish_chandra.inner_group_centre
-/
theorem enveloping_comp (a b : s →ₗ⁅ℂ⁆ s) (u : U) :
    (lift ℂ ((ι ℂ).comp (a.comp b))) u = (lift ℂ ((ι ℂ).comp a)) ((lift ℂ ((ι ℂ).comp b)) u) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι X => simp only [lift_ι_apply,LieHom.comp_apply]
  | algebraMap r => simp
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
  | mul u v hu hv => rw [map_mul,map_mul,map_mul,hu,hv]

/-- Extension of the identity is the identity.

Blueprint: harish_chandra.inner_group_centre
-/
theorem enveloping_identity (u : U) : (lift ℂ ((ι ℂ).comp LieHom.id)) u = u := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι X => exact lift_ι_apply _ _ _
  | algebraMap r => simp
  | add u v hu hv => rw [map_add,hu,hv]
  | mul u v hu hv => rw [map_mul,hu,hv]

set_option maxHeartbeats 1900000 in
/-- The full inner group fixes the centre elementwise.

Blueprint: harish_chandra.inner_group_centre
-/
theorem inner_group_centre (a : s ≃ₗ[ℂ] s) (h : a ∈ innerGroup s) :
    ∃ e : s ≃ₗ⁅ℂ⁆ s, (∀ Y, e Y = a Y) ∧
      ∀ z : Subalgebra.center ℂ U, (lift ℂ ((ι ℂ).comp e.toLieHom)) z.val = z.val := by
  let _ : Module ℚ s := Module.compHom s (algebraMap ℚ ℂ)
  unfold innerGroup at h
  induction h using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨X,hx,he⟩ := ha
    have hb (Y Z : s) : a ⁅Y,Z⁆ = ⁅a Y,a Z⁆ := by
      rw [he,he,he,nilpotent_ad_bracket X hx]
    let e : s ≃ₗ⁅ℂ⁆ s :=
      ⟨⟨a.toLinearMap,fun {Y Z} ↦ hb Y Z⟩,a.symm,a.left_inv,a.right_inv⟩
    exact ⟨e,fun _ ↦ rfl,enveloping_exp_centre X hx e.toLieHom he⟩
  | one => exact ⟨LieEquiv.refl,fun _ ↦ rfl,fun _ ↦ enveloping_identity _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨e,he,he'⟩ := ha
    obtain ⟨d,hd,hd'⟩ := hb
    refine ⟨d.trans e,fun X ↦ ?_,fun z ↦ ?_⟩
    · rw [LieEquiv.trans_apply,he,hd]
      rfl
    · exact (enveloping_comp e.toLieHom d.toLieHom _).trans
        ((congrArg ((lift ℂ ((ι ℂ).comp e.toLieHom))) (hd' z)).trans (he' z))
  | inv a _ ha =>
    obtain ⟨e,he,he'⟩ := ha
    refine ⟨e.symm,fun X ↦ ?_,fun z ↦ ?_⟩
    · apply a.injective
      rw [← he,LieEquiv.apply_symm_apply]
      exact (a.apply_symm_apply X).symm
    · have h₁ : e.symm.toLieHom.comp e.toLieHom = LieHom.id :=
        LieHom.ext (fun Y ↦ e.symm_apply_apply Y)
      refine (congrArg ((lift ℂ ((ι ℂ).comp e.symm.toLieHom))) (he' z).symm).trans ?_
      rw [← enveloping_comp,h₁,enveloping_identity]

/-- No connectedness condition is imposed on the compact group.

Blueprint: harish_chandra.inner_group_centre
-/
theorem inner_compact_centre {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    (P : HarishChandraPair K g) (j : s →ₗ⁅ℂ⁆ g)
    (h : ∀ k, ∃ a ∈ innerGroup s, ∀ Y, P.adjoint k (j Y) = j (a Y)) (k : K) :
    ∃ a : s →ₗ⁅ℂ⁆ s, (∀ Y, P.adjoint k (j Y) = j (a Y)) ∧
      ∀ z : Subalgebra.center ℂ U, (lift ℂ ((ι ℂ).comp a)) z.val = z.val := by
  obtain ⟨a,ha,hk⟩ := h k
  obtain ⟨e,he,he'⟩ := inner_group_centre a ha
  exact ⟨e.toLieHom,fun Y ↦ (hk Y).trans (congrArg j (he Y).symm),he'⟩

end Langlands.HarishChandra
