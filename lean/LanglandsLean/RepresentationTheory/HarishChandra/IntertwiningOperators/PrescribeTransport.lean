import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PrescribeEndpoints
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardTransport

/-! # A prescribed operator in an equivalent realization of each standard module -/

noncomputable section

open Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {g : Type*} [LieRing g] [LieAlgebra ℂ g] {I : Type*} {C : I → Finset ι} {x w : Ω}
  {π : I → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V} {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  {U : I → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  {τ : ∀ i, Representation ℂ (FreeMonoid (K ⊕ g)) (U i)}

set_option maxHeartbeats 1500000 in
/-- Transport preserves a prescribed normalization at the two extreme chambers.

Blueprint: harish_chandra.prescribe_transport
-/
theorem IsStandardSystem.prescribe_transport (h : IsStandardSystem ρ π C w x D)
    (s t : I) (hs : ∀ i, C s ⊆ C i)
    (hu : ∀ B : Hom ρ (π s x) ρ (π t x), ∃! c : ℂ, B = c • D s t)
    (a : ∀ i, (joint ρ (π i x)).Equiv (τ i))
    (T : IntertwiningMap (τ s) (τ t)) (hn : T ≠ 0)
    (hz : s = t → ∀ v, T (a s v) = a t v) :
    ∃ F : ∀ i j, Hom ρ (π i x) ρ (π j x), IsStandardSystem ρ π C w x F ∧
      let B := fun i j ↦ transport (a i) (a j) 1 (F i j)
      B s t = T ∧ (∀ i, B i i = IntertwiningMap.id _) ∧
      (∀ i j, C i ⊆ C j → B i j ≠ 0) ∧
      ∀ i j k, C i ⊆ C j → C j ⊆ C k → B i k = (B j k).comp (B i j) := by
  obtain ⟨F,hF,he⟩ := h.prescribe_endpoints s t hs hu (a s) (a t) T hn hz
  exact ⟨F,hF,he,hF.transfer a⟩

end Langlands.HarishChandra
