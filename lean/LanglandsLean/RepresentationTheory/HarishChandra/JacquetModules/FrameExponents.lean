import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FrameBoundary
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.QuotientLieGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.SubmoduleLieGeneration

/-! # Ordinary comparison on all submodules of an algebraic representation -/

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
  {u' : Type*} [LieRing u'] [LieAlgebra ℂ u'] [Module.Finite ℂ u']
  {i' : u' →ₗ⁅ℂ⁆ g} {M : Set g}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2100000 in
/-- A lower ray comparison for the annihilator quotient of every submodule.

Blueprint: harish_chandra.frame_exponents
-/
theorem opposite_exponents_of_frames {L R : Set g} {b : g}
    (hm : PositivePerturbation L (-a) (-b)) (hn : PositivePerturbation R a b)
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ R)
    (hF : ∀ t : ℝ, 0 < t → Nonempty (OppositeFrame.{w} P L i (-a + (t : ℂ) • (-b))))
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ L)
    (hM : Submodule.span ℂ M = Submodule.span ℂ L)
    (hN : Submodule.span ℂ N = Submodule.span ℂ R)
    (h : IsGKModule P ρ σ) (hv : IsFinitelyGeneratedLieAction (σ.comp i'))
    (hd : IsFinitelyGeneratedLieAction ((dualLie h).comp i)) (χ : ℂ) :
    OppositeExponents h M N a χ := by
  intro C he
  let X := GK.submodule (X := ofActions h) C
  let d := dualLie X.compatible
  obtain ⟨f,hf,hf'⟩ := (Submodule.ne_bot_iff _).mp he
  obtain ⟨hu,ha⟩ := mem_eigenforms.mp hf
  have hz : power (X.differential '' M) 1 ≤ LinearMap.ker f := by
    refine power_le fun Y hy v _ ↦ ?_
    obtain ⟨Z,hZ,rfl⟩ := hy
    exact hu _ ⟨Z,hZ,rfl⟩ v
  rw [power_span X.differential hM] at hz
  obtain ⟨q,hq,heq,hq'⟩ := dual_restriction h C
  have h₁ : IsFinitelyGeneratedLieAction (X.differential.comp i') :=
    lie_generation_of_embedding hv C.toSubmodule.subtype Subtype.val_injective (fun _ _ ↦ rfl)
  have h₂ : IsFinitelyGeneratedLieAction (d.comp i) :=
    lie_generation_of_surjection hd q hq (fun x ↦ hq' (i x))
  have hp : power (Set.range (X.differential.comp i')) = power (X.differential '' L) := by
    have hb := power_span X.differential hi'
    rw [← Set.range_comp] at hb
    exact hb
  have hfin := finite_coinvariants _ h₁
  rw [hp] at hfin
  obtain ⟨t,ht,g',hg,hg',hw⟩ := frame_boundary hm hn hi hF X.compatible h₂ f hf'
    (fun _ hx ↦ hz hx) ha
  rw [← power_span d hN] at hg'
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
