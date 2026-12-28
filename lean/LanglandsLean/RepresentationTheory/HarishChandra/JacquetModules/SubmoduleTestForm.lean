import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaGrading
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundedSubmodules
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteSubmodule
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetBounds

/-! # An ordinary eigenform inside each nonzero submodule -/

noncomputable section

open LieAlgebra Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} [HasCentralRadical ℂ g]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {i : u →ₗ⁅ℂ⁆ g} {a : Submodule ℂ g} {H : g} {B : Finset g}
  {b c : ℝ} (hI : Osborne.IsIwasawa P i a H B)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hI in
set_option maxHeartbeats 1250000 in
/-- An ordinary eigenform on a smaller submodule suffices for testing
vanishing on the given submodule.

Blueprint: harish_chandra.submodule_test_form
-/
theorem submodule_test_form (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ)
    (C : Subrepresentation (joint ρ σ)) (hc : C ≠ ⊥) :
    ∃ (U : Subrepresentation (joint ρ σ)) (f : Dual ℂ V) (η : ℂ),
      U ≤ C ∧ (∃ v ∈ U, f v ≠ 0) ∧ (∀ Y, ∀ v ∈ U, f (σ (i Y) v) = 0) ∧
      ∀ v ∈ U, f (σ H v) = η • f v := by
  have := P.finite
  have hn : ∃ v ∈ C, v ≠ 0 := by
    by_contra! he
    exact hc (bot_unique fun v hv ↦ he v hv)
  obtain ⟨v,hv,hv₀⟩ := hn
  obtain ⟨U,hu,hm,hc'⟩ := finite_submodule h ha {v} (Set.finite_singleton _)
  let M := GK.submodule (X := ofActions h) U
  have : Nontrivial M.obj :=
    ⟨⟨(⟨v,hu (Set.mem_singleton v)⟩ : U.toSubmodule),0,fun e ↦ hv₀ (congrArg Subtype.val e)⟩⟩
  have hf := finite_coinvariants _ (hI.good hc').finite
  have hne := hI.nonzero hc'
  have hs := hI.weights M.differential
  obtain ⟨S,_,hw⟩ := hs
  have hst : ∀ w ∈ power (Set.range (M.differential.comp i)) 1,
      M.differential H w ∈ power (Set.range (M.differential.comp i)) 1 := by
    rw [hI.powers]
    exact fun _ hw' ↦ grading_stable hw _ hw'
  obtain ⟨φ,η,hφ,he,hη⟩ := exists_ordinary_eigenform hne hst
  obtain ⟨r,hr⟩ := U.toSubmodule.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.toSubmodule.subtype_injective)
  let f := φ.comp r
  have heq (w : U.toSubmodule) : f w.val = φ w := congrArg φ (LinearMap.congr_fun hr w)
  refine ⟨U,f,η,hm C (Set.singleton_subset_iff.mpr hv),?_,?_,?_⟩
  · by_contra! hz
    exact hφ (LinearMap.ext fun w ↦ (heq w).symm.trans (hz w.val w.property))
  · intro Y w hw
    let x : U.toSubmodule := ⟨w,hw⟩
    exact (heq (M.differential (i Y) x)).trans (he _ (apply_mem
      (Set.mem_range_self (f := M.differential.comp i) Y)
      (show x ∈ power (Set.range (M.differential.comp i)) 0 from Submodule.mem_top)))
  intro w hw
  let x : U.toSubmodule := ⟨w,hw⟩
  exact (heq (M.differential H x)).trans ((hη x).trans (congrArg (η • ·) (heq x).symm))

end Langlands.HarishChandra.Jacquet
