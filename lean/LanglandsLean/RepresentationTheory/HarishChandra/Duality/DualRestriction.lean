import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualMorphism
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairActions
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient

/-! # Restricting finite linear forms to a pair submodule -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V}
  {P : HarishChandraPair K g} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  (h : IsGKModule P ρ σ) (C : Subrepresentation (joint ρ σ))

set_option quotPrecheck false
local notation "Y" => (GK.submodule (X := ofActions h) C)
local notation "D" => (finitePart ρ.dual).toSubmodule
local notation "E" => (finitePart (Y).compact.dual).toSubmodule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restriction to a submodule is onto on finite duals and hence
identifies the finite dual of the submodule with the quotient
by its annihilator.

Blueprint: harish_chandra.dual_restriction
-/
theorem dual_restriction :
    ∃ q : D →ₗ[ℂ] E, Function.Surjective q ∧
      (∀ f v, (q f).val v = f.val v.val) ∧
      ∀ X f, q (dualLie h X f) = dualLie (Y).compatible X (q f) := by
  let j : Hom (Y).compact (Y).differential ρ σ :=
    mkHom C.toSubmodule.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let q := Hom.contragredient (Y).compatible h j
  refine ⟨q.toLinearMap,?_,fun _ _ ↦ rfl,Hom.lie q⟩
  let S : Subrepresentation ρ :=
    ⟨C.toSubmodule,fun k ↦ C.apply_mem_toSubmodule (FreeMonoid.of (.inl k))⟩
  obtain ⟨r,hr⟩ := equivariant_retraction (h.1.semisimple P.reductive) S
  intro f
  obtain ⟨U,hu,hU⟩ := f.property
  let a : U.toRepresentation.IntertwiningMap ρ.dual :=
    ⟨r.toLinearMap.dualMap.comp U.toSubmodule.subtype,fun k ↦
      LinearMap.ext fun b ↦ LinearMap.ext fun v ↦ by
        change b.val (S.toRepresentation k⁻¹ (r v)) = b.val (r (ρ k⁻¹ v))
        rw [r.isIntertwining]⟩
  let u : U.toSubmodule := ⟨f.val,hu⟩
  refine ⟨⟨a u,a.range _ _,⟨u,rfl⟩,Module.Finite.range a.toLinearMap⟩,?_⟩
  refine Subtype.ext (LinearMap.ext fun v ↦ ?_)
  exact congrArg f.val (hr v)

end Langlands.HarishChandra
