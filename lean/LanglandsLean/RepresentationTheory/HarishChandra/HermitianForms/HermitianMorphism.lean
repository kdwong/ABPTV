import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDuality
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction

/-! # Invariant forms and morphisms to a Hermitian dual -/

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

/-- A sesquilinear form obtained by composition with a Hermitian duality.

Blueprint: harish_chandra.hermitian_morphism
-/
def dualityForm (D : W ≃ₗ⋆[ℂ] (finitePart ρ.dual).toSubmodule)
    (T : Hom ρ σ τ d) : V →ₗ⋆[ℂ] Dual ℂ V :=
  (finitePart ρ.dual).toSubmodule.subtype.comp (D.toLinearMap.comp T.toLinearMap)

/-- The composition is invariant under both real actions.

Blueprint: harish_chandra.hermitian_morphism
-/
theorem IsHermitianDuality.invariant (h : IsHermitianDuality r U ρ σ τ d D)
    (T : Hom ρ σ τ d) : IsInvariantSesquilinear r U ρ σ (dualityForm D T) := by
  constructor
  · intro k v w
    change (D (T (ρ (r k) v))).val (ρ (r k) w) = _
    have he : T (ρ (r k) v) = τ (r k) (T v) := T.group.isIntertwining _ _ _ _
    rw [he]
    exact h.compact k _ _
  intro X hX v w
  change (D (T (σ X v))).val w + _ = _
  rw [T.lie]
  exact h.lie X hX _ _

set_option maxHeartbeats 1900000 in
/-- Every invariant form is uniquely given by a morphism, including degenerate forms.

Blueprint: harish_chandra.hermitian_morphism
-/
theorem IsHermitianDuality.morphism (h : IsHermitianDuality r U ρ σ τ d D)
    (hr : G.Dense r) (hv : G.IsRational ρ) (hw : G.IsRational τ)
    (hu : Submodule.span ℂ U = ⊤) {B : V →ₗ⋆[ℂ] Dual ℂ V}
    (hb : IsInvariantSesquilinear r U ρ σ B) :
    ∃! T : Hom ρ σ τ d, dualityForm D T = B := by
  obtain ⟨F,hF,_⟩ := sesquilinear_image (r := r) hv
    (fun f hf ↦ hr fun k ↦ by rw [hf k,map_zero]) B hb.compact
  let T : V →ₗ[ℂ] W := D.symm.toLinearMap.comp F
  have he (v) : (D (T v)).val = B v := by
    change (D (D.symm (F v))).val = _
    rw [D.apply_symm_apply,hF]
  have hk (k : C) (v : V) : T (ρ (r k) v) = τ (r k) (T v) := by
    apply D.injective
    refine Subtype.ext (LinearMap.ext fun w ↦ ?_)
    let x := ρ (r k)⁻¹ w
    have hh : w = ρ (r k) x := by
      unfold x
      rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
    rw [hh,he,h.compact,he,hb.compact]
  have hK (k : K) (v : V) : T (ρ k v) = τ k (T v) :=
    hr.ext_vector (f := fun x ↦ T (ρ x v)) (g := fun x ↦ τ x (T v))
      (fun l ↦ hv.2 v (l.comp T)) (hw.2 (T v)) (fun c ↦ hk c v) k
  have hL (X) (v : V) : T (σ X v) = d X (T v) := by
    have hx : X ∈ Submodule.span ℂ U := by rw [hu]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem Y hY =>
      apply D.injective
      refine Subtype.ext (LinearMap.ext fun w ↦ ?_)
      have hy := h.lie Y hY (T v) w
      rw [he] at hy
      rw [he,eq_neg_of_add_eq_zero_left (hb.lie Y hY v w),eq_neg_of_add_eq_zero_left hy]
    | zero => simp
    | add X Y _ _ h₁ h₂ => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,h₁,h₂]
    | smul c X _ h₁ => rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,h₁]
  refine ⟨mkHom T hK hL,LinearMap.ext he,fun A hA ↦ ?_⟩
  ext v
  apply D.injective
  exact Subtype.ext ((LinearMap.congr_fun hA v).trans (he v).symm)

end Langlands.HarishChandra
