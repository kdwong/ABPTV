import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneTrace
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.GoodFiltration
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneGenerators
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneCompact
import Mathlib.RepresentationTheory.Invariants

/-! # Nilradical generation via a covariant matrix -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {u : Type*} [LieRing u] [LieAlgebra ℂ u] (i : u →ₗ⁅ℂ⁆ g)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι g)

set_option quotPrecheck false
local notation "L₀" => (LinearMap.range i.toLinearMap ⊔ LinearMap.range P.embedding.toLinearMap ⊔
  P.adjoint.invariants)

set_option maxHeartbeats 1800000 in
/-- A good filtration for a Lie subalgebra from a matrix of adjoint
coordinates which is diagonal modulo that subalgebra, the compact
Lie algebra and the fixed directions.

Blueprint: harish_chandra.osborne_covariant
-/
theorem good_of_matrix (h : IsHarishChandraModule P ρ σ)
    (ha : ∀ k, ∃ U B : Matrix ι ι ℂ, U * B = 1 ∧ B * U = 1 ∧
      ∀ j l, P.adjoint k (A j l) = ∑ p, ∑ q, (U j p * B q l) • A p q)
    (hd : ∀ j k, j ≠ k → A j k ∈ L₀)
    (hs : L₀ ⊔ Submodule.span ℂ (Set.range fun j ↦ A j j) = ⊤) :
    HasGoodFiltration σ i := by
  have := P.finite
  obtain ⟨W,hf,hg,hk,ht⟩ := stable_generators h
  let s := symbol σ W i
  have hz : L₀ ≤ LinearMap.ker s := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro _ ⟨Y,rfl⟩
      exact symbol_nil σ W i Y
    · rintro _ ⟨Y,rfl⟩
      exact symbol_stable σ W i _ (hk Y)
    intro X hX
    apply symbol_stable σ W i X
    refine ht (σ X) fun k ↦ LinearMap.ext fun v ↦ ?_
    exact ((h.1.2.1 k X v).trans (by rw [hX k]; rfl)).symm
  obtain ⟨n,hn⟩ := degree_of_traces σ W i A L₀ hz hd hs
    (fun d _ ↦ ht _ (compact_trace A h.1 ha d))
  exact ⟨W,hf,hg,n,hn⟩

/-- Finite generation over a Lie subalgebra from a matrix of adjoint
coordinates which is diagonal modulo that subalgebra, the compact
Lie algebra and the fixed directions.

Blueprint: harish_chandra.osborne_covariant
-/
theorem finite_of_matrix (h : IsHarishChandraModule P ρ σ)
    (ha : ∀ k, ∃ U B : Matrix ι ι ℂ, U * B = 1 ∧ B * U = 1 ∧
      ∀ j l, P.adjoint k (A j l) = ∑ p, ∑ q, (U j p * B q l) • A p q)
    (hd : ∀ j k, j ≠ k → A j k ∈ L₀)
    (hs : L₀ ⊔ Submodule.span ℂ (Set.range fun j ↦ A j j) = ⊤) :
    IsFinitelyGeneratedLieAction (σ.comp i) := by
  have := P.finite
  exact (good_of_matrix i A h ha hd hs).finite

end Langlands.HarishChandra.Osborne
