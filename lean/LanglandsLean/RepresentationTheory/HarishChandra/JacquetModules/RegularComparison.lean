import LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.OppositeFrame
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.CompactLowerRay
import LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.IwasawaFrame

/-! # Ordinary comparison at a regular grading -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {N : Set g} {a : g} {i : u →ₗ⁅ℂ⁆ g} {χ : ℂ}

universe w

variable [Module.Finite ℂ u] [LieModule.IsNilpotent u u]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- No assumption on the action of individual compact types is needed.

Blueprint: harish_chandra.regular_comparison
-/
theorem OppositeFrame.compare (M : OppositeFrame P N i a) (h : IsGKModule P ρ σ)
    [Module.Finite ℂ (V ⧸ power (σ '' N) 1)]
    (hg : IsFinitelyGeneratedLieAction ((dualLie h).comp i))
    (f : Dual ℂ V) (hf : f ≠ 0) (hu : ∀ v ∈ power (σ '' N) 1, f v = 0)
    (he : ∀ v, f (σ a v) = χ • f v) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ g : Dual ℂ (finitePart ρ.dual).toSubmodule, g ≠ 0 ∧
      (∀ w ∈ power (Set.range ((dualLie h).comp i)) 1, g w = 0) ∧
      ∀ w, g (dualLie h (-a) w) = (χ - t) • g w := by
  obtain ⟨μ,q,hq,hn,hx,hμ⟩ := M.joint_weight f hf hu he
  obtain ⟨d,hd,hF⟩ := iwasawa_frame M.compact M.extremal M.grading M.directions
    M.cone M.real M.transverse h q hn hx hμ
  exact compact_lower_ray h M.compact q hq hx M.nonneg M.weight M.span hg hd hF

end Langlands.HarishChandra.Jacquet
