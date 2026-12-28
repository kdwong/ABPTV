import LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteSubmodule
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower

/-! # Nilradical powers in unions of Harish-Chandra modules -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  (h : IsGKModule P ρ σ)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include h in
set_option maxHeartbeats 900000 in
/-- Each element of a nilradical power belongs to the same power
on some Harish-Chandra submodule.

Blueprint: harish_chandra.finite_power
-/
theorem finite_power (ha : P.group.FiniteMultiplicities ρ) (R : Set g)
    {v : V} {d : ℕ} (hv : v ∈ power (σ '' R) d) :
    ∃ U : Subrepresentation (joint ρ σ),
      let X := GK.submodule (X := ofActions h) U
      IsHarishChandraModule P X.compact X.differential ∧
        v ∈ (power (X.differential '' R) d).map U.toSubmodule.subtype := by
  let F (U : Subrepresentation (joint ρ σ)) (j : ℕ) :=
    (power ((GK.submodule (X := ofActions h) U).differential '' R) j).map U.toSubmodule.subtype
  let D (j : ℕ) : Submodule ℂ V :=
    { carrier := {x | ∃ S : Set V, S.Finite ∧
        ∀ U : Subrepresentation (joint ρ σ), S ⊆ U → x ∈ F U j}
      zero_mem' := ⟨∅,Set.finite_empty,fun _ _ ↦ Submodule.zero_mem _⟩
      add_mem' := by
        rintro _ _ ⟨S,hs,hx⟩ ⟨T,ht,hy⟩
        exact ⟨S ∪ T,hs.union ht,fun U hu ↦ (F U j).add_mem
          (hx U (Set.subset_union_left.trans hu)) (hy U (Set.subset_union_right.trans hu))⟩
      smul_mem' := by
        rintro a _ ⟨S,hs,hx⟩
        exact ⟨S,hs,fun U hu ↦ (F U j).smul_mem a (hx U hu)⟩ }
  have hd (j) : power (σ '' R) j ≤ D j := by
    induction j with
    | zero =>
      intro x _
      exact ⟨{x},Set.finite_singleton _,fun U hu ↦
        ⟨⟨x,hu (Set.mem_singleton x)⟩,Submodule.mem_top,rfl⟩⟩
    | succ j ih =>
      apply power_le
      rintro _ ⟨Y,hy,rfl⟩ x hx
      obtain ⟨S,hs,he⟩ := ih hx
      refine ⟨S,hs,fun U hu ↦ ?_⟩
      obtain ⟨w,hw,rfl⟩ := he U hu
      exact ⟨_,apply_mem (Set.mem_image_of_mem _ hy) hw,rfl⟩
  obtain ⟨S,hs,he⟩ := hd d hv
  obtain ⟨U,hu,_,hf⟩ := finite_submodule h ha S hs
  exact ⟨U,hf,he U hu⟩

end Langlands.HarishChandra.Jacquet
