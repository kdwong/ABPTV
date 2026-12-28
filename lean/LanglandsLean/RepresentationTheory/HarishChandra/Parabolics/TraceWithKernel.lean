import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.TraceDirectSum

/-! # Trace comparison with a third summand in the kernel -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Parabolic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Traces on two summands, using the opposite action on the second one.

Blueprint: harish_chandra.trace_with_kernel
-/
theorem trace_with_kernel (U W Z : Submodule ℂ V) (ht : U ⊔ W ⊔ Z = ⊤)
    (hd : Disjoint U W) (hz : Disjoint (U ⊔ W) Z)
    (D : End ℂ V) (hD : LinearMap.trace ℂ V D = 0) (h₀ : ∀ v ∈ Z, D v = 0)
    (A : End ℂ U) (B : End ℂ W) (ha : ∀ u, (A u).val = D u.val) (hb : ∀ w, (B w).val = -D w.val) :
    LinearMap.trace ℂ U A = LinearMap.trace ℂ W B := by
  let f := U.subtype.coprod W.subtype
  have hf : Function.Injective f := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)
    rintro ⟨u,w⟩ (he : u.val + w.val = 0)
    have hu : u.val = 0 := Submodule.disjoint_def.mp hd _ u.property
      (by rw [eq_neg_of_add_eq_zero_left he]; exact W.neg_mem w.property)
    rw [hu,zero_add] at he
    exact Prod.ext (Subtype.ext hu) (Subtype.ext he)
  have hr : LinearMap.range f = U ⊔ W := by
    rw [LinearMap.range_coprod,Submodule.range_subtype,Submodule.range_subtype]
  have he : LinearMap.range (LinearMap.id : End ℂ V) =
      LinearMap.range f ⊔ LinearMap.range Z.subtype := by
    rw [hr,Submodule.range_subtype,ht,LinearMap.range_id]
  have h₁ (v) (z : Z) (h : f v = Z.subtype z) : f v = 0 := by
    apply Submodule.disjoint_def.mp hz
    · rw [← hr]
      exact ⟨v,rfl⟩
    · rw [h]
      exact z.property
  have h₂ (v : U × W) : f ((A.prodMap (-B)) v) = D (f v) := by
    change (A v.1).val + (-B v.2).val = D (v.1.val + v.2.val)
    rw [ha,map_add,Submodule.coe_neg,hb,neg_neg]
  have h₃ := trace_direct_sum f Z.subtype LinearMap.id hf Subtype.val_injective
    Function.injective_id h₁ he (A.prodMap (-B)) 0 D D h₂ (fun v ↦ (h₀ _ v.property).symm)
    (fun _ ↦ rfl)
  rw [hD,LinearMap.trace_prodMap',map_neg,map_zero,add_zero,← sub_eq_add_neg] at h₃
  exact sub_eq_zero.mp h₃.symm

end Langlands.HarishChandra.Parabolic
