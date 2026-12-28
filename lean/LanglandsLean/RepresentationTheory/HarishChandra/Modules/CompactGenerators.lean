import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairActions
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Serre

/-! # Generation by a finite family of compact submodules -/

noncomputable section

open Langlands.RealCoveringGroups UniversalEnvelopingAlgebra

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {P : HarishChandraPair K g}
  (h : IsGKModule P ρ σ)

include h

/-- Joint generation by a finite compact submodule gives generation
over the enveloping algebra.

Blueprint: harish_chandra.compact_generators
-/
theorem finite_generation_of_compact (S : Subrepresentation ρ)
    (hS : Module.Finite ℂ S.toSubmodule)
    (hn : ∀ B : Subrepresentation (joint ρ σ), S.toSubmodule ≤ B.toSubmodule → B = ⊤) :
    IsFinitelyGeneratedLieAction σ := by
  let R := UniversalEnvelopingAlgebra ℂ g
  let a := lift ℂ σ
  let : Module R V := Module.compHom V a.toRingHom
  let : IsScalarTower ℂ R V := ⟨fun c u w ↦ by
    change a (c • u) w = c • a u w
    rw [map_smul, LinearMap.smul_apply]⟩
  let L := Submodule.span R (S.toSubmodule : Set V)
  let B := L.restrictScalars ℂ
  have hK (k : K) : B ≤ B.comap (ρ k) := by
    intro w hw
    change ρ k w ∈ L
    change w ∈ Submodule.span R (S.toSubmodule : Set V) at hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span (S.apply_mem_toSubmodule k hw)
    | zero => rw [map_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | smul u x _ hx =>
      change ρ k (lift ℂ σ u x) ∈ L
      rw [enveloping_covariance h]
      exact L.smul_mem (adjointU P k u) hx
  have hg (Y : g) : B ≤ B.comap (σ Y) := by
    intro w hw
    change σ Y w ∈ L
    rw [← envelopingAction_ι_apply]
    exact L.smul_mem (ι ℂ Y) hw
  have ht : stable B hK hg = ⊤ := hn _ (fun _ hx ↦ Submodule.subset_span hx)
  have hL : L = ⊤ := top_unique fun w _ ↦
    (show w ∈ stable B hK hg from ht.symm ▸ Submodule.mem_top)
  have hfg : L.FG := (Module.Finite.iff_fg.mp hS).span
  exact (Module.finite_def.mpr (hL ▸ hfg : (⊤ : Submodule R V).FG) : Module.Finite R V)

/-- The sum of finitely many compact submodules is finite dimensional.

Blueprint: harish_chandra.compact_generators
-/
theorem finite_generation_of_components {ι : Type*} [Finite ι] (S : ι → Subrepresentation ρ)
    (hS : ∀ i, Module.Finite ℂ (S i).toSubmodule)
    (hn : ∀ B : Subrepresentation (joint ρ σ),
      (∀ i, (S i).toSubmodule ≤ B.toSubmodule) → B = ⊤) :
    IsFinitelyGeneratedLieAction σ := by
  let L : Submodule ℂ V := ⨆ i, (S i).toSubmodule
  have hs (k) : L ≤ L.comap (ρ k) := by
    unfold L
    refine iSup_le fun i ↦ ?_
    intro x hx
    exact (le_iSup (fun j ↦ (S j).toSubmodule) i) ((S i).apply_mem_toSubmodule k hx)
  let U : Subrepresentation ρ := ⟨L,fun k _ hx ↦ hs k hx⟩
  apply finite_generation_of_compact h U
  · change Module.Finite ℂ (⨆ i, (S i).toSubmodule : Submodule ℂ V)
    infer_instance
  intro B hB
  exact hn B (fun i ↦ (le_iSup (fun j ↦ (S j).toSubmodule) i).trans hB)

end Langlands.HarishChandra
