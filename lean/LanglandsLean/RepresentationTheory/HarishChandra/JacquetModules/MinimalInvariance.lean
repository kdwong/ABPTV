import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.MinimalPairings
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JointGradedPairing

/-! # A fixed pairing for each submodule -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {P : HarishChandraPair K g}
  (h : IsGKModule P ρ σ)


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A single pairing on each pair of minimal Jacquet modules
suffices for all strictly positive perturbations.

Blueprint: harish_chandra.minimal_invariance
-/
theorem HasMinimalPairings.of_joint {M N L R : Set g} {a b : g}
    (hm : PositivePerturbation L (-a) (-b)) (hn : PositivePerturbation R a b)
    (hM : Submodule.span ℂ M = Submodule.span ℂ L)
    (hN : Submodule.span ℂ N = Submodule.span ℂ R)
    (hp : ∀ C : Subrepresentation (joint ρ σ),
      let X := GK.submodule (X := ofActions h) C
      let d := dualLie X.compatible
      Module.Finite ℂ (X.obj ⧸ power (X.differential '' L) 1) ∧
      Module.Finite ℂ ((finitePart X.compact.dual).toSubmodule ⧸ power (d '' R) 1) ∧
      JointGradedPairing X.differential d hm hn) :
    HasMinimalPairings h M N a := by
  refine ⟨L,R,b,hm,hn,hM,hN,fun C ↦ ?_⟩
  obtain ⟨hv,hw,hl⟩ := hp C
  exact ⟨hv,hw,fun _ ht ↦ hl.perturb ht⟩

end Langlands.HarishChandra.Jacquet
