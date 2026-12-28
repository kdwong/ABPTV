import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation

/-! # Finite spaces of compact test forms -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}

/-- A finite space of forms stable by precomposition with compact
infinitesimal operators separates any given nonzero vector from zero.

Blueprint: harish_chandra.compact_tests
-/
theorem compact_tests (h : IsGKModule P ρ σ) {v : V} (hv : v ≠ 0) :
    ∃ R : Submodule ℂ (Dual ℂ V), Module.Finite ℂ R ∧
      (∀ X, ∀ f ∈ R, f.comp (σ (P.embedding X)) ∈ R) ∧ ∃ f ∈ R, f v ≠ 0 := by
  obtain ⟨f,hf,_⟩ := exists_dual_annihilator h ⊥
    (show v ∉ (⊥ : Subrepresentation (joint ρ σ)) from hv)
  obtain ⟨U,hU,hfin⟩ := (contragredient h).1.1 f
  let L := U.toSubmodule
  let R := L.map (finitePart ρ.dual).toSubmodule.subtype
  refine ⟨R,by unfold R L; infer_instance,?_,f.val,⟨f,hU,rfl⟩,hf⟩
  rintro X _ ⟨q,hq,rfl⟩
  have hm : dualLie h (P.embedding X) q ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun b ↦ ?_
    obtain ⟨a,ha,he⟩ := (contragredient h).2.2 X q (b.comp L.mkQ)
    have hz : a = 0 := P.group.separates fun k ↦ by
      rw [ha,LinearMap.comp_apply,Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero L).mpr (U.apply_mem_toSubmodule k hq),map_zero,map_zero]
    exact he.symm.trans (hz ▸ map_zero _)
  refine ⟨_,L.neg_mem hm,LinearMap.ext fun w ↦ ?_⟩
  exact neg_neg (q.val (σ (P.embedding X) w))

end Langlands.HarishChandra.Osborne
