import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PrescribeLong
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardTransport

/-! # A prescribed operator in independent realizations of the two end modules -/

noncomputable section

open Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {g : Type*} [LieRing g] [LieAlgebra ℂ g] {I : Type*} {C : I → Finset ι} {x w : Ω}
  {π : I → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V} {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {α : Representation ℂ (FreeMonoid (K ⊕ g)) X}
  {β : Representation ℂ (FreeMonoid (K ⊕ g)) Y}

set_option maxHeartbeats 1500000 in
/-- The given end modules may use independent presentations of the two parabolics.

Blueprint: harish_chandra.prescribe_endpoints
-/
theorem IsStandardSystem.prescribe_endpoints (h : IsStandardSystem ρ π C w x D)
    (s t : I) (hs : ∀ i, C s ⊆ C i)
    (hu : ∀ B : Hom ρ (π s x) ρ (π t x), ∃! c : ℂ, B = c • D s t)
    (a : (joint ρ (π s x)).Equiv α) (b : (joint ρ (π t x)).Equiv β)
    (T : IntertwiningMap α β) (hn : T ≠ 0) (hz : s = t → ∀ v, T (a v) = b v) :
    ∃ F : ∀ i j, Hom ρ (π i x) ρ (π j x), IsStandardSystem ρ π C w x F ∧
      transport a b 1 (F s t) = T := by
  let B := transport a.symm b.symm 1 T
  have he (v) : B v = b.symm (T (a v)) := by
    unfold B
    rw [transport_apply,one_smul]
    rfl
  have ht : transport a b 1 B = T := by
    refine DFunLike.ext _ _ fun v ↦ ?_
    rw [transport_apply,one_smul,he,Representation.Equiv.apply_symm_apply,
      Representation.Equiv.apply_symm_apply]
  have hn' : B ≠ 0 := by
    intro hh
    apply hn
    rw [← ht,hh]
    refine DFunLike.ext _ _ fun v ↦ ?_
    rw [transport_apply,one_smul]
    exact map_zero _
  have h₀ (h : s = t) (v) : B v = v := by
    rw [he,hz h,Representation.Equiv.symm_apply_apply]
  obtain ⟨F,hF,hB,_⟩ := h.prescribe_long s t hs hu B hn' h₀
  exact ⟨F,hF,(congrArg (transport a b 1) hB).trans ht⟩

end Langlands.HarishChandra
