import LanglandsLean.RepresentationTheory.HarishChandra.Duality.SimpleSocle

/-! # The finite bidual in the category of algebraic pair modules -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ)

set_option quotPrecheck false
local notation "F" => (finitePart ρ.dual).toSubmodule

include ha

/-- The bidual bijection is simultaneous for the two actions.

Blueprint: harish_chandra.bidual_evaluation
-/
theorem bidual_evaluation :
    ∃ j : Hom ρ σ (dual (dual ρ)) (dualLie (contragredient h)),
      Function.Bijective j ∧ ∀ v (f : F), (j v).val f = f.val v := by
  let q : ρ.IntertwiningMap (dual ρ).dual :=
    ⟨(F).subtype.flip, fun k ↦ LinearMap.ext fun v ↦ LinearMap.ext fun f ↦ by
      change f.val (ρ k v) = f.val (ρ (k⁻¹)⁻¹ v)
      rw [inv_inv]⟩
  have hf (v) : q v ∈ (finitePart (dual ρ).dual).toSubmodule := by
    obtain ⟨U,hu,hU⟩ := h.1.1 v
    let a : U.toRepresentation.IntertwiningMap (dual ρ).dual :=
      ⟨q.toLinearMap.comp U.toSubmodule.subtype,
        fun k ↦ LinearMap.ext fun z ↦ q.isIntertwining _ _ k z.val⟩
    exact ⟨a.range _ _,⟨⟨_,hu⟩,rfl⟩,Module.Finite.range a.toLinearMap⟩
  let j : Hom ρ σ (dual (dual ρ)) (dualLie (contragredient h)) :=
    mkHom (q.toLinearMap.codRestrict _ hf)
      (fun k v ↦ Subtype.ext (q.isIntertwining _ _ k v)) (fun X v ↦
        Subtype.ext (LinearMap.ext fun f ↦ (neg_neg (f.val (σ X v))).symm))
  refine ⟨j,⟨?_,?_⟩,fun _ _ ↦ rfl⟩
  · intro v w he
    exact (finite_double_dual h ha (j w)).unique
      (fun f ↦ by rw [← he]; rfl) (fun _ ↦ rfl)
  · intro z
    obtain ⟨v,hv,_⟩ := finite_double_dual h ha z
    exact ⟨v,Subtype.ext (LinearMap.ext fun f ↦ (hv f).symm)⟩

end Langlands.HarishChandra
