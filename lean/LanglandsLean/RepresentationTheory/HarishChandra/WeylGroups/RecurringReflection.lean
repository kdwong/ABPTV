import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.OrdinaryReflection

/-! # Reflection acts on recurring slopes even on the walls -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {K g u I V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} [HasCentralRadical ℂ g] [HasCentralRadical ℂ P.group.Lie]
  {ρ : Representation ℂ K V} {σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {i : u →ₗ⁅ℂ⁆ g} {Z : I → g} {s : I → I} {r b : I → ℂ}


/-- When the reflection fixes the slope, no change of intercept is necessary.

Blueprint: harish_chandra.recurring_reflection
-/
theorem MinimalWall.reflect_slope (F : MinimalWall P i Z r s)
    (h : ∀ z, IsGKModule P ρ (σ z))
    {S : Set V} (hS : S.Countable) (hV : Submodule.span ℂ S = ⊤)
    (hb : ∃ c : I → ℂ,
      ¬{z : ℂ | IsOrdinaryWeight (σ z) i Z (fun y ↦ c y + z * b y)}.Countable) :
    ∃ c : I → ℂ,
      ¬{z : ℂ | IsOrdinaryWeight (σ z) i Z (fun y ↦ c y + z * b (s y))}.Countable := by
  obtain ⟨c,hc⟩ := hb
  by_cases he : ∃ y, b (s y) ≠ b y
  · exact ⟨fun y ↦ c (s y) - r (s y) + r y,F.reflect h hS hV he hc⟩
  push Not at he
  exact ⟨c,by simpa only [he] using hc⟩

end Langlands.HarishChandra.Parabolic
