import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SystemScalars

/-! # Equality of increasing operators under changes of normalization -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra.IsStandardSystem

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V}

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {J₀ : Type*} {C : J₀ → Finset ι} {x w : Ω}
  {π : J₀ → Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  (hd : IsStandardSystem ρ π C w x D)

include hd

set_option maxHeartbeats 1300000 in
/-- Simultaneous renormalization preserves equality on a common compact space.

Blueprint: harish_chandra.match_normalization
-/
theorem match_normalization {l : Type*} [LieRing l] [LieAlgebra ℂ l]
    {π' : J₀ → Ω → l →ₗ⁅ℂ⁆ End ℂ V}
    {D' B' : ∀ i j, Hom ρ (π' i x) ρ (π' j x)}
    (hd' : IsStandardSystem ρ π' C w x D')
    (he : ∀ i j, C i ⊆ C j → ∀ v, D' i j v = D i j v)
    (s : J₀) (hs : ∀ i, C s ⊆ C i) (hb' : IsStandardSystem ρ π' C w x B') :
    ∃ B : ∀ i j, Hom ρ (π i x) ρ (π j x), IsStandardSystem ρ π C w x B ∧
      ∀ i j, C i ⊆ C j → ∀ v, B' i j v = B i j v := by
  obtain ⟨c,_,hc,hr⟩ := hd'.scalars s hs B'
    (fun i ↦ (hb'.regular s i (hs i)).1) (fun i j ↦ hb'.product s i j (hs i))
    (fun i j hij ↦ (hb'.regular i j hij).2.1)
  let B := fun i j ↦ (c j / c i) • D i j
  refine ⟨B,hd.rescale c hc B (fun _ _ _ ↦ rfl),fun i j hij v ↦ ?_⟩
  rw [hr i j hij]
  exact congrArg ((c j / c i) • ·) (he i j hij v)

end Langlands.HarishChandra.IsStandardSystem
