import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CompactGenerators
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraSubquotients

/-! # Finite subsets of admissible algebraic modules -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  (h : IsGKModule P ρ σ)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include h in
set_option maxHeartbeats 900000 in
/-- The least joint submodule containing a finite set is Harish-Chandra.

Blueprint: harish_chandra.finite_submodule
-/
theorem finite_submodule (ha : P.group.FiniteMultiplicities ρ)
    (S : Set V) (hs : S.Finite) :
    ∃ U : Subrepresentation (joint ρ σ), S ⊆ U ∧
      (∀ T : Subrepresentation (joint ρ σ), S ⊆ T → U ≤ T) ∧
      let X := GK.submodule (X := ofActions h) U
      IsHarishChandraModule P X.compact X.differential := by
  let π := joint ρ σ
  let L := Submodule.span ℂ {v | ∃ w ∈ S, ∃ m, π m w = v}
  let U : Subrepresentation π := ⟨L,fun a ↦ by
    intro x hx
    have hl : L ≤ L.comap (π a) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w,hw,m,rfl⟩
      change π a (π m w) ∈ L
      exact Submodule.subset_span ⟨w,hw,a*m,by rw [map_mul,End.mul_apply]⟩
    exact hl hx⟩
  have hS (w : V) (hw : w ∈ S) : w ∈ U :=
    Submodule.subset_span (show w ∈ {v | ∃ w ∈ S, ∃ m, π m w = v} from
      ⟨w,hw,1,by rw [map_one,End.one_apply]⟩)
  have hU (T : Subrepresentation π) (hT : S ⊆ T) : U ≤ T := by
    change L ≤ T.toSubmodule
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w,hw,m,rfl⟩
    exact T.apply_mem_toSubmodule m (hT hw)
  refine ⟨U,fun _ ↦ hS _,hU,?_⟩
  let X := GK.submodule (X := ofActions h) U
  let q : X.compact.IntertwiningMap ρ := ⟨U.toSubmodule.subtype,fun _ ↦ rfl⟩
  refine ⟨X.compatible,ha.of_injective q U.toSubmodule.subtype_injective,?_⟩
  have := hs.to_subtype
  choose R hr hf using fun v : S ↦ X.compatible.1.1 (⟨v.val,hS _ v.property⟩ : U.toSubmodule)
  refine finite_generation_of_components X.compatible R hf ?_
  rw [GK.joint_eq]
  intro B hB
  let T : Subrepresentation π :=
    ⟨B.toSubmodule.map U.toSubmodule.subtype,fun m ↦ by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,B.apply_mem_toSubmodule m hx,rfl⟩⟩
  have ht := hU T (fun v hv ↦ ⟨⟨v,hS _ hv⟩,hB ⟨v,hv⟩ (hr ⟨v,hv⟩),rfl⟩)
  refine top_unique fun v _ ↦ ?_
  obtain ⟨w,hw,he⟩ := ht (show v.val ∈ U from v.property)
  exact (show w = v from Subtype.ext he) ▸ hw

end Langlands.HarishChandra
