import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualMorphism
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.IntertwinerTransport

/-! # Faithfulness of the finite contragredient -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}
  (h : IsGKModule P ρ σ) (j : IsGKModule P τ δ)
  (f : Hom ρ σ τ δ)

/-- The finite transpose detects every nonzero morphism of pair modules.

Blueprint: harish_chandra.nonzero_contragredient
-/
theorem Hom.contragredient_ne_zero (hf : f ≠ 0) : Hom.contragredient h j f ≠ 0 := by
  have hv : ∃ v, f v ∉ (⊥ : Subrepresentation (joint τ δ)) := by
    by_contra! hh
    exact hf (DFunLike.ext _ _ fun v ↦ hh v)
  obtain ⟨v,hv⟩ := hv
  obtain ⟨l,hl,_⟩ := exists_dual_annihilator j ⊥ hv
  intro he
  apply hl
  rw [← Hom.contragredient_apply h j f,he]
  rfl

/-- Changing realizations by isomorphisms preserves nonvanishing.

Blueprint: harish_chandra.nonzero_contragredient
-/
theorem transport_nonzero {A B X Y Z : Type*} [Monoid A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    {π : Representation ℂ A B} {π' : Representation ℂ A X}
    {η : Representation ℂ A Y} {η' : Representation ℂ A Z}
    (b : π.Equiv π') (c : η.Equiv η') {r : ℂ} (hr : r ≠ 0)
    {T : π.IntertwiningMap η} (hn : T ≠ 0) : transport b c r T ≠ 0 := by
  intro he
  apply hn
  refine DFunLike.ext _ _ fun v ↦ ?_
  have hx : r • c (T (b.symm (b v))) = 0 := DFunLike.congr_fun he (b v)
  rw [b.symm_apply_apply,smul_eq_zero,or_iff_right hr] at hx
  exact c.injective (hx.trans (map_zero c).symm)

end Langlands.HarishChandra
