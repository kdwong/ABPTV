import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularComparison
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.MinimalPairings

/-! # Ordinary comparison on a face by positive perturbation -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {N : Set g} {a : g} {i : u →ₗ⁅ℂ⁆ g} {χ : ℂ}

universe w

variable [Module.Finite ℂ g] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Regular gradings in the two minimal parabolics suffice at a singular grading.

Blueprint: harish_chandra.frame_boundary
-/
theorem frame_boundary {L R : Set g} {b : g}
    (hm : PositivePerturbation L (-a) (-b)) (hn : PositivePerturbation R a b)
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ R)
    (hF : ∀ t : ℝ, 0 < t → Nonempty (OppositeFrame.{w} P L i (-a + (t : ℂ) • (-b))))
    (h : IsGKModule P ρ σ)
    [Module.Finite ℂ (V ⧸ power (σ '' L) 1)]
    (hg : IsFinitelyGeneratedLieAction ((dualLie h).comp i))
    (f : Dual ℂ V) (hf : f ≠ 0) (hu : ∀ v ∈ power (σ '' L) 1, f v = 0)
    (he : ∀ v, f (σ (-a) v) = χ • f v) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ g : Dual ℂ (finitePart ρ.dual).toSubmodule, g ≠ 0 ∧
      (∀ w ∈ power (dualLie h '' R) 1, g w = 0) ∧
      ∀ w, g (dualLie h a w) = (χ - t) • g w := by
  have hp : power (Set.range ((dualLie h).comp i)) = power (dualLie h '' R) := by
    have heq := power_span (dualLie h) hi
    rw [← Set.range_comp] at heq
    exact heq
  have hfin := finite_coinvariants _ hg
  rw [hp] at hfin
  refine boundary_exponent (U := power (σ '' L) 1) (L := power (dualLie h '' R) 1)
    (hm.actions_commute σ) (hn.actions_commute (dualLie h))
    (fun _ hv ↦ hm.stable σ 1 hv) (fun _ hv ↦ positive_stable σ hm.interior 1 hv)
    (fun _ hv ↦ hn.stable (dualLie h) 1 hv)
    (fun _ hv ↦ positive_stable (dualLie h) hn.interior 1 hv) ?_ f hf hu he
  intro t ht μ v hv hw hw'
  rw [← map_smul σ,← map_add σ] at hw'
  rw [← map_smul (dualLie h),← map_add (dualLie h)]
  obtain ⟨M⟩ := hF t ht
  obtain ⟨s,hs,q,hq,hq',ha⟩ := M.compare h hg v hv hw hw'
  rw [hp] at hq'
  simp only [neg_add,neg_neg,smul_neg] at ha
  exact ⟨s,hs,q,hq,hq',ha⟩

end Langlands.HarishChandra.Jacquet
