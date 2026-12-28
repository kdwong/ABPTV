import LanglandsLean.RepresentationTheory.HarishChandra.Duality.CompactLift

/-! # The contragredient of a morphism of pair modules -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.Hom

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}
  (h : IsGKModule P ρ σ) (j : IsGKModule P τ δ)
  (f : Hom ρ σ τ δ)

/-- Restrict the transpose to the two finite contragredients.

Blueprint: harish_chandra.hom_contragredient
-/
def contragredient : Hom (dual τ) (dualLie j) (dual ρ) (dualLie h) := by
  let t : τ.dual.IntertwiningMap ρ.dual :=
    ⟨f.toLinearMap.dualMap, fun k ↦ LinearMap.ext fun l ↦ LinearMap.ext fun x ↦ by
      change l (τ k⁻¹ (f x)) = l (f (ρ k⁻¹ x))
      exact congrArg l ((Hom.group f).isIntertwining _ _ k⁻¹ x).symm⟩
  have ht (l : (finitePart τ.dual).toSubmodule) : t l.val ∈ (finitePart ρ.dual).toSubmodule := by
    obtain ⟨U, hl, hu⟩ := l.property
    let a : U.toRepresentation.IntertwiningMap ρ.dual :=
      ⟨t.toLinearMap.comp U.toSubmodule.subtype,
        fun k ↦ LinearMap.ext fun w ↦ t.isIntertwining _ _ k w.val⟩
    exact ⟨a.range _ _,⟨⟨_,hl⟩,rfl⟩, Module.Finite.range a.toLinearMap⟩
  refine mkHom ((t.toLinearMap.comp (finitePart τ.dual).toSubmodule.subtype).codRestrict
    (finitePart ρ.dual).toSubmodule ht) (fun k l ↦ Subtype.ext (t.isIntertwining _ _ k l.val)) ?_
  intro X l
  refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
  change -l.val (δ X (f x)) = -l.val (f (σ X x))
  rw [Hom.lie f]

/-- The evaluation formula for the finite transpose.

Blueprint: harish_chandra.hom_contragredient
-/
theorem contragredient_apply (l : (finitePart τ.dual).toSubmodule) (x : V) :
    (contragredient h j f l).val x = l.val (f x) := rfl

/-- A quotient map induces an embedding of the finite dual.

Blueprint: harish_chandra.hom_contragredient
-/
theorem contragredient_injective (hf : Function.Surjective f) :
    Function.Injective (contragredient h j f) := by
  intro l r he
  refine Subtype.ext (LinearMap.ext fun w ↦ ?_)
  obtain ⟨v,rfl⟩ := hf w
  exact LinearMap.congr_fun (congrArg Subtype.val he) v

end Langlands.HarishChandra.Hom
