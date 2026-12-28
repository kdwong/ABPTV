import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.SimultaneousExponents
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaGrading
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundedExponents
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteSubmodule
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCoinvariants

/-! # A uniform bound on exponents of arbitrary submodules -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

open Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u n : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [LieRing n] [LieAlgebra ℂ n] [HasCentralRadical ℂ g]
  {i : u →ₗ⁅ℂ⁆ g} {H Δ : g} {S : Set g} {j : n →ₗ⁅ℂ⁆ g}
  (hr : IsRefinement i H Δ S j)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι g)
  (ho : ∀ k l, k ≠ l → A k l ∈ LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S)
  (hs : LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S ⊔
    Submodule.span ℂ (Set.range fun k ↦ A k k) = ⊤)
  (ha : ∀ k, ⁅Δ,A k k⁆ = 0)

include hr ho hs ha

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {a : Submodule ℂ g} {B : Finset g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1200000 in
/-- A module with finite multiplicities and scalar traces has bounded
ordinary exponents on all submodules, even without finite generation.

Blueprint: harish_chandra.bounded_by_traces
-/
theorem IsRefinement.bounded_by_traces (hI : IsIwasawa P i a H B)
    (h : IsGKModule P ρ σ) (had : P.group.FiniteMultiplicities ρ)
    (ht : ∀ d : ℕ, 0 < d → ∃ c : ℂ, ∀ v, (A.map σ ^ d).trace v = c • v) :
    ∃ b c : ℝ, HasBoundedExponents ρ σ i H b c := by
  classical
  have := P.finite
  let R := {η : ℂ | ∃ (U : Subrepresentation (joint ρ σ)) (f : Dual ℂ V),
    (∃ v ∈ U, f v ≠ 0) ∧ (∀ Y, ∀ v ∈ U, f (σ (i Y) v) = 0) ∧
      ∀ v ∈ U, f (σ H v) = η • f v}
  choose U f hf hu he using fun z : R ↦ z.property
  choose v hv hv' using hf
  choose L hL hl hc using fun z : R ↦ finite_submodule h had {v z} (Set.finite_singleton _)
  have hm (z : R) : L z ≤ U z := hl z _ (Set.singleton_subset_iff.mpr (hv z))
  let M (z : R) := GK.submodule (X := ofActions h) (L z)
  let π (z : R) := (M z).differential
  let q (z : R) := (L z).toSubmodule.subtype
  have hq (z : R) (X w) : q z (π z X w) = σ X (q z w) := rfl
  have : ∀ z, Module.Finite ℂ ((M z).obj ⧸ power (Set.range ((π z).comp i)) 1) :=
    fun z ↦ finite_coinvariants _ (hI.good (hc z)).finite
  have h₀ (z : R) : (f z).comp (q z) ≠ 0 := fun e ↦
    hv' z (LinearMap.congr_fun e ⟨v z,hL z (Set.mem_singleton _)⟩)
  have hfin := hr.simultaneous_exponents A ho hs ha (V := fun z ↦ (M z).obj) π
    (fun z ↦ z.val) (fun z ↦ (f z).comp (q z)) h₀
    (fun z Y w ↦ hu z Y _ (hm z w.property)) (fun z w ↦ he z _ (hm z w.property)) (by
      intro d hd
      obtain ⟨c,hc'⟩ := ht d hd
      refine ⟨c,fun z w ↦ (L z).toSubmodule.subtype_injective ?_⟩
      exact (trace_natural A (q z) (hq z) d w).trans ((hc' _).trans (map_smul (q z) c w).symm))
  have hb := hfin.image Complex.re
  obtain ⟨b,hb'⟩ := hb.bddBelow
  obtain ⟨c,hc'⟩ := hb.bddAbove
  refine ⟨b,c,fun T a η h₁ h₂ h₃ ↦ ?_⟩
  have hη : η.re ∈ Complex.re '' Set.range (fun z : R ↦ z.val) :=
    ⟨η,⟨⟨η,T,a,h₁,h₂,h₃⟩,rfl⟩,rfl⟩
  exact ⟨hb' hη,hc' hη⟩

end Langlands.HarishChandra.Osborne
