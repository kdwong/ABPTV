import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundaryPairing
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PairedExponents

/-! # Opposite exponents from the minimal Jacquet pairings -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {P : HarishChandraPair K g}
  (h : IsGKModule P ρ σ)

/-- A change of spanning family gives the same filtration in every representation.

Blueprint: harish_chandra.minimal_pairings
-/
theorem power_span {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
    {M N : Set g} (σ : g →ₗ⁅ℂ⁆ End ℂ V) (he : Submodule.span ℂ M = Submodule.span ℂ N) :
    power (σ '' M) = power (σ '' N) := by
  apply power_eq_of_span
  have hh := congrArg (Submodule.map σ.toLinearMap) he
  rw [Submodule.map_span,Submodule.map_span] at hh
  exact hh

/-- Assume pairings only on the two minimal Jacquet modules.
The simultaneous root vectors can be chosen in the respective spans.

Blueprint: harish_chandra.minimal_pairings
-/
def HasMinimalPairings (M N : Set g) (a : g) : Prop :=
  ∃ (L R : Set g) (b : g) (hm : PositivePerturbation L (-a) (-b))
      (hn : PositivePerturbation R a b),
    Submodule.span ℂ M = Submodule.span ℂ L ∧ Submodule.span ℂ N = Submodule.span ℂ R ∧
    ∀ C : Subrepresentation (joint ρ σ),
      let X := GK.submodule (X := ofActions h) C
      let d := dualLie X.compatible
      Module.Finite ℂ (X.obj ⧸ power (X.differential '' L) 1) ∧
      Module.Finite ℂ ((finitePart X.compact.dual).toSubmodule ⧸ power (d '' R) 1) ∧
      ∀ t : ℝ, ∀ ht : 0 < t, GradedPairing (positive_stable X.differential (hm.positive ht))
        (positive_stable d (hn.positive ht))

variable {h} {M N : Set g} {a : g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1650000 in
/-- Compare the minimal ordinary exponents at the boundary grading.

Blueprint: harish_chandra.minimal_pairings
-/
theorem HasMinimalPairings.compare (hp : HasMinimalPairings h M N a) (χ : ℂ) :
    OppositeExponents h M N a χ := by
  obtain ⟨L,R,b,hm,hn,hM,hN,hp⟩ := hp
  intro C he
  let X := GK.submodule (X := ofActions h) C
  let d := dualLie X.compatible
  obtain ⟨hr,hs,hl⟩ := hp C
  obtain ⟨f,hf,hf'⟩ := (Submodule.ne_bot_iff _).mp he
  obtain ⟨hu,ha⟩ := mem_eigenforms.mp hf
  have hz : power (X.differential '' M) 1 ≤ LinearMap.ker f := by
    refine power_le fun Y hy v _ ↦ ?_
    obtain ⟨Z,hZ,rfl⟩ := hy
    exact hu _ ⟨Z,hZ,rfl⟩ v
  rw [power_span X.differential hM] at hz
  obtain ⟨t,ht,g',hg,hg',hw⟩ := boundary_pairing hm hn hl f hf' (fun _ hv ↦ hz hv) ha
  rw [← power_span d hN] at hg'
  obtain ⟨q,hq,heq,hq'⟩ := dual_restriction h C
  refine ⟨t,ht,g'.comp q,?_,?_,?_,?_⟩
  · intro e
    apply hg
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨w,rfl⟩ := hq v
    exact LinearMap.congr_fun e w
  · intro v hv
    have eq : q v = 0 := Subtype.ext (LinearMap.ext fun y ↦
      (heq v y).trans (hv y.val y.property))
    rw [LinearMap.comp_apply,eq,map_zero]
  · exact fun v hv ↦ hg' _ (map_power (R := N) (T := q)
      (σ := dualLie h) (τ := d) hq' 1 hv)
  · intro v
    rw [LinearMap.comp_apply,hq']
    exact hw _

end Langlands.HarishChandra.Jacquet
