import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.MinimalInvariance

/-! # Reverse comparison for the whole restricted dual -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {P : HarishChandraPair K g}
  (h : IsGKModule P ρ σ)

/-- The reverse pairing is needed for the full module alone.

Blueprint: harish_chandra.reverse_pairing
-/
def HasReversePairing (M N : Set g) (a : g) : Prop :=
  ∃ (L R : Set g) (b : g) (hm : PositivePerturbation L (-a) (-b))
      (hn : PositivePerturbation R a b),
    Submodule.span ℂ M = Submodule.span ℂ L ∧ Submodule.span ℂ N = Submodule.span ℂ R ∧
    Module.Finite ℂ (V ⧸ power (σ '' L) 1) ∧
    Module.Finite ℂ ((finitePart ρ.dual).toSubmodule ⧸ power (dualLie h '' R) 1) ∧
    JointGradedPairing (dualLie h) σ hn hm

variable {h} {M N : Set g} {a : g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000 in
/-- The existence of a minimal eigenform on the dual yields an
ordinary eigenform on the original module on the lower ray.

Blueprint: harish_chandra.reverse_pairing
-/
theorem HasReversePairing.ordinary (hp : HasReversePairing h M N a) {χ : ℂ}
    (he : eigenforms (joint (dual ρ) (dualLie h)) ((fun X ↦ FreeMonoid.of (.inr X)) '' N)
      (FreeMonoid.of (.inr a)) χ ≠ ⊥) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ f : Dual ℂ V, f ≠ 0 ∧ (∀ v ∈ power (σ '' M) 1, f v = 0) ∧
      ∀ v, f (σ (-a) v) = (χ - t) • f v := by
  obtain ⟨L,R,b,hm,hn,hM,hN,hr,hs,hl⟩ := hp
  obtain ⟨f,hf,hf'⟩ := (Submodule.ne_bot_iff _).mp he
  obtain ⟨hu,ha⟩ := mem_eigenforms.mp hf
  have hz : power (dualLie h '' N) 1 ≤ LinearMap.ker f := by
    refine power_le fun Y hy v _ ↦ ?_
    obtain ⟨Z,hZ,rfl⟩ := hy
    exact hu _ ⟨Z,hZ,rfl⟩ v
  rw [power_span (dualLie h) hN] at hz
  rw [power_span σ hM]
  exact boundary_pairing hn hm (fun _ ht ↦ hl.perturb ht) f hf' (fun _ hv ↦ hz hv) ha

end Langlands.HarishChandra.Jacquet
