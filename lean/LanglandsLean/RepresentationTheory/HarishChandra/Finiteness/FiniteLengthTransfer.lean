import LanglandsLean.RepresentationTheory.HarishChandra.Families.ComparisonIdeal
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteLocalUnits
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CompactGenerators
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteSaturation
import LanglandsLean.RepresentationTheory.HarishChandra.Families.CompressedTransfer

/-! # Transfer of finite generation by compact projections -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ δ : Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1650000 in
/-- Generic equivalences need not specialize. Finite length on one
side gives finite generation on the other at the given parameter.

Blueprint: harish_chandra.finite_length_transfer
-/
theorem finite_length_transfer
    (h : IsGKModule P ρ (δ x)) (ha : P.group.FiniteMultiplicities ρ)
    (hd : ∀ f : Ω → ℂ, f ∈ R → (∀ z ∈ S, f z = 0) → f x = 0)
    (hσ : ∀ m, PreservesSections R (fun z ↦ joint ρ (σ z) m))
    (hδ : ∀ m, PreservesSections R (fun z ↦ joint ρ (δ z) m))
    (he : ∀ z ∈ S, Nonempty (Representation.Equiv (joint ρ (σ z)) (joint ρ (δ z))))
    (hn : WellFounded ((· > ·) : Subrepresentation (joint ρ (σ x)) → _ → Prop))
    (hl : WellFounded ((· < ·) : Subrepresentation (joint ρ (σ x)) → _ → Prop)) :
    IsFinitelyGeneratedLieAction (δ x) := by
  classical
  let e := fun z (hz : z ∈ S) ↦ Classical.choice (he z hz)
  have hs := h.1.semisimple P.reductive
  obtain ⟨F,hF⟩ := finite_local_units _ hn hl
  choose U hU hu _ p hp hc using fun v : V ↦ finite_projection P.reductive h.1 ha v v
  have hec (v : V) (z : Ω) (hz : z ∈ S) (w : V) :
      e z hz (p v w).val = (p v (e z hz w)).val :=
    hc v (Hom.group (e z hz).toIntertwiningMap) w
  let restrict {d : g →ₗ⁅ℂ⁆ End ℂ V} (C : Subrepresentation (joint ρ d)) :
      Subrepresentation ρ :=
    ⟨C.toSubmodule,fun k ↦ C.apply_mem_toSubmodule (FreeMonoid.of (.inl k))⟩
  apply finite_generation_of_components h (fun i : F ↦ U i.val) (fun i ↦ hU _)
  intro W hW
  let I := comparisonIdeal (fun z ↦ joint ρ (σ z)) (fun z ↦ joint ρ (δ z)) R x e W
  have hi : IsOperatorIdeal (joint ρ (σ x)) I := comparison_ideal _ _ _ _ e W hσ hδ
  have hfix (v : V) (hv : v ∈ F) : ∃ T ∈ I, T v = v := by
    let T := (U v).toSubmodule.subtype.comp (p v).toLinearMap
    refine ⟨T,⟨fun C _ hw ↦ central_preserves hs (p v) (hc v) (restrict C) hw,
      _,_,PreservesSections.const T,PreservesSections.const T,rfl,hec v,
      fun w ↦ hW ⟨v,hv⟩ (p v w).property⟩,?_⟩
    exact congrArg Subtype.val (hp v ⟨v,hu v⟩)
  refine top_unique fun v _ ↦ ?_
  obtain ⟨T,⟨_,A,B,hA,hB,hx,he',hw⟩,ht⟩ := hF I hi hfix (U v).toSubmodule (hU v)
  have := hU v
  have hh := compressed_transfer hd hA hB (U v).toSubmodule.subtype (p v).toLinearMap
    (hp v) (fun z hz ↦ ⟨(e z hz).toLinearEquiv,he' z hz,hec v z hz⟩)
    (fun u ↦ by rw [hx]; exact ht u.val u.property)
  obtain ⟨w,hw'⟩ := hh ⟨v,hu v⟩
  have hw₀ : (p v (B x w.val)).val = v := congrArg Subtype.val hw'
  rw [← hw₀]
  exact central_preserves hs (p v) (hc v) (restrict W) (hw _)

end Langlands.HarishChandra
