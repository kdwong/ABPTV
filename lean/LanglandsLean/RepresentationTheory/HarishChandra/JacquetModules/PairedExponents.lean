import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.GradedPairing
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPositive
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OppositeExponents

/-! # Opposite ordinary exponents from graded pairings -/

noncomputable section

open Langlands.RealCoveringGroups Module Polynomial

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {P : HarishChandraPair K g}
  (h : IsGKModule P ρ σ) {a : g} {M N : Set g} {χ : ℂ}
  (hM : ∀ Y ∈ M, ∃ c : ℝ, 0 < c ∧ ⁅-a,Y⁆ = (c : ℂ) • Y)
  (hN : ∀ Y ∈ N, ∃ c : ℝ, 0 < c ∧ ⁅a,Y⁆ = (c : ℂ) • Y)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1500000 in
/-- Ordinary comparison follows from the individual graded pairings
of submodules with their finite contragredients.

Blueprint: harish_chandra.paired_exponents
-/
theorem OppositeExponents.of_pairing
    (hp : ∀ C : Subrepresentation (joint ρ σ),
      let X := GK.submodule (X := ofActions h) C
      let d := dualLie X.compatible
      (∃ p : Polynomial ℂ, p ≠ 0 ∧
        ∀ v, aeval (X.differential (-a)) p v ∈ power (X.differential '' M) 1) ∧
      (∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ v, aeval (d a) p v ∈ power (d '' N) 1) ∧
      GradedPairing (positive_stable X.differential hM) (positive_stable d hN)) :
    OppositeExponents h M N a χ := by
  intro C he
  let X := GK.submodule (X := ofActions h) C
  let d := dualLie X.compatible
  obtain ⟨p₁,p₂,hl⟩ := hp C
  obtain ⟨S,hS,hs⟩ := positive_grading X.differential hM
  obtain ⟨T,hT,ht⟩ := positive_grading d hN
  obtain ⟨f,hf,hf'⟩ := (Submodule.ne_bot_iff _).mp he
  obtain ⟨hu,ha⟩ := mem_eigenforms.mp hf
  have hz : power (X.differential '' M) 1 ≤ LinearMap.ker f := by
    refine power_le fun Y hy v _ ↦ ?_
    obtain ⟨Z,hZ,rfl⟩ := hy
    exact hu _ ⟨Z,hZ,rfl⟩ v
  obtain ⟨t,ht,g',hg,hn,hw⟩ := hl.ordinary hs hS p₁ ht hT p₂ f hf' (fun _ hv ↦ hz hv) ha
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
  · exact fun v hv ↦ hn _ (map_power (R := N) (T := q)
      (σ := dualLie h) (τ := d) hq' 1 hv)
  · intro v
    rw [LinearMap.comp_apply,hq']
    exact hw _

end Langlands.HarishChandra.Jacquet
