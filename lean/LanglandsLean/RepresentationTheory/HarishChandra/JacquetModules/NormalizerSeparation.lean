import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.SimpleDualCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetGenerators
import Mathlib.Algebra.Lie.Normalizer

/-! # Separation by compact translates of the first coinvariant quotient -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

open Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V u : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {i : u →ₗ⁅ℂ⁆ g} {a : Submodule ℂ g} {H : g} {B : Finset g}

/-- Stability of the kernel under the Lie normalizer of the inducing radical.

Blueprint: harish_chandra.normalizer_separation
-/
theorem normalizer_stable (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {X : g}
    (hx : X ∈ i.range.normalizer) :
    power (Set.range (σ.comp i)) 1 ≤ (power (Set.range (σ.comp i)) 1).comap (σ X) := by
  have hr : Set.range (σ.comp i) = σ '' (i.range : Set g) := Set.range_comp σ i
  rw [hr]
  exact lie_stable σ X ((i.range.mem_normalizer_iff X).mp hx) 1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The ordinary quotient of a simple module separates by compact translates.

Blueprint: harish_chandra.normalizer_separation
-/
theorem IsIwasawa.first_separation [HasCentralRadical ℂ g]
    [(joint ρ σ).IsIrreducible] (hI : IsIwasawa P i a H B)
    (hn : ∀ A ∈ a, A ∈ i.range.normalizer)
    (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ) :
    let L := power (Set.range (σ.comp i)) 1
    Module.Finite ℂ (V ⧸ L) ∧ ∀ v, (∀ k, ρ k v ∈ L) → v = 0 := by
  have := P.finite
  have : Nontrivial V := by
    by_contra! hs
    exact (bot_ne_top : (⊥ : Subrepresentation (joint ρ σ)) ≠ ⊤)
      (top_unique fun v _ ↦ (show v = 0 from Subsingleton.elim _ _))
  have hg := finite_generation_of_greatest h ⊥
    ⟨bot_ne_top,fun C hc ↦ ((eq_bot_or_eq_top C).resolve_right hc).le⟩
  have hv : IsHarishChandraModule P ρ σ := ⟨h,ha,hg⟩
  let L := power (Set.range (σ.comp i)) 1
  have hsum (X) : ∃ Y Z, X = i.range.normalizer.incl Y + P.embedding Z := by
    obtain ⟨u,z,A,hA,he⟩ := hI.sum X
    refine ⟨⟨i u + A,i.range.normalizer.add_mem
      (i.range.le_normalizer (i.mem_range_self _)) (hn _ hA)⟩,z,?_⟩
    exact he.trans (add_right_comm _ _ _)
  have hp (X : i.range.normalizer) (v : V) (hv : L.mkQ v = 0) :
      L.mkQ (σ (i.range.normalizer.incl X) v) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (normalizer_stable σ X.property ((Submodule.Quotient.mk_eq_zero _).mp hv))
  let M := joint ρ σ
  let D := ⨅ w, L.comap (M w)
  have hd (x : V) : x ∈ D ↔ ∀ w, M w x ∈ L := by simp only [D,Submodule.mem_iInf,
    Submodule.mem_comap]
  let U : Subrepresentation M := ⟨D,fun w v hv ↦ (hd _).mpr fun z ↦ by
    rw [← Module.End.mul_apply, ← map_mul]
    exact (hd v).mp hv _⟩
  have hU : U ≠ ⊤ := by
    intro hU
    refine hI.nonzero hv (top_unique fun v _ ↦ ?_)
    have hh : v ∈ U := hU.symm ▸ Submodule.mem_top
    simpa only [map_one, Module.End.one_apply] using (hd v).mp hh 1
  have he (v : V) (hw : ∀ w, L.mkQ (joint ρ σ w v) = 0) : v = 0 := by
    have hh : v ∈ U := (hd v).mpr fun w ↦ (Submodule.Quotient.mk_eq_zero _).mp (hw w)
    rw [(eq_bot_or_eq_top U).resolve_right hU] at hh
    exact hh
  exact ⟨finite_coinvariants _ (hI.good hv).finite,
    fun v hk ↦ compact_separation h _ hsum L.mkQ hp he v fun k ↦
      (Submodule.Quotient.mk_eq_zero _).mpr (hk k)⟩

end Langlands.HarishChandra.Osborne
