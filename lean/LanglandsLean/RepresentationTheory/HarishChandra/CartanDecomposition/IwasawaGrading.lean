import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneIwasawa
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.NonzeroCoinvariants

/-! # Infinitesimal Iwasawa decomposition and the height grading -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {u : Type*} [LieRing u] [LieAlgebra ℂ u]

/-- The infinitesimal hypotheses on the split component and the root
vectors of a minimal Iwasawa decomposition.

Blueprint: harish_chandra.iwasawa_grading
-/
structure IsIwasawa (P : HarishChandraPair K g) (i : u →ₗ⁅ℂ⁆ g)
    (a : Submodule ℂ g) (H : g) (B : Finset g) : Prop where
  centre : ∀ Z ∈ center ℂ g, Z ∈ LinearMap.range i.toLinearMap ⊔
    LinearMap.range P.embedding.toLinearMap ⊔ P.adjoint.invariants
  sum : ∀ X, ∃ (Y : u) (Z : P.group.Lie) (A : g), A ∈ a ∧ X = i Y + P.embedding Z + A
  compact : ∀ A ∈ a, ∀ Z, killingForm ℂ g A (P.embedding Z) = 0
  radical : ∀ A ∈ a, ∀ Y, killingForm ℂ g A (i Y) = 0
  abelian : ∀ A ∈ a, ∀ D ∈ a, ⁅A,D⁆ = 0
  semisimple : ∀ A ∈ a, (ad ℂ g A).IsSemisimple
  span : Submodule.span ℂ (Set.range i) = Submodule.span ℂ (B : Set g)
  pairs : ∀ X ∈ B, ∃ (Y : g) (Z : P.group.Lie) (n : ℕ), 0 < n ∧ X + Y = P.embedding Z ∧
    ⁅H,X⁆ = (n : ℂ) • X ∧ ⁅Y,H⁆ = (n : ℂ) • Y

variable {P : HarishChandraPair K g} {i : u →ₗ⁅ℂ⁆ g}
  {a : Submodule ℂ g} {H : g} {B : Finset g} (h : IsIwasawa P i a H B)

include h

/-- The associated graded is finitely generated over the smaller algebra.

Blueprint: harish_chandra.iwasawa_grading
-/
theorem IsIwasawa.good [HasCentralRadical ℂ g] (hv : IsHarishChandraModule P ρ σ) :
    HasGoodFiltration σ i :=
  good_iwasawa i hv a h.centre h.sum h.compact h.radical h.abelian h.semisimple

/-- Every nonzero Harish-Chandra module has nonzero coinvariants.

Blueprint: harish_chandra.iwasawa_grading
-/
theorem IsIwasawa.nonzero [HasCentralRadical ℂ g] [Nontrivial V]
    (hv : IsHarishChandraModule P ρ σ) :
    Jacquet.power (Set.range (σ.comp i)) 1 ≠ ⊤ :=
  (h.good hv).nonzero_coinvariants hv.1 H B
    (fun _ hx ↦ h.span.le (Submodule.subset_span hx)) h.pairs

/-- All the weights of the given generators are at least one.

Blueprint: harish_chandra.iwasawa_grading
-/
theorem IsIwasawa.weights (σ : g →ₗ⁅ℂ⁆ End ℂ V) :
    ∃ S : Finset ℝ, (∀ t ∈ S, 1 ≤ t) ∧
      ∀ Y ∈ σ '' (B : Set g), ∃ t ∈ S, ∀ v, σ H (Y v) - Y (σ H v) = (t : ℂ) • Y v := by
  classical
  choose Y Z n hn _ he _ using fun X : B ↦ h.pairs X X.property
  refine ⟨Finset.univ.image (fun X : B ↦ (n X : ℝ)),?_,?_⟩
  · intro t ht
    obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp ht
    exact_mod_cast hn X
  rintro _ ⟨X,hX,rfl⟩
  let j : B := ⟨X,hX⟩
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ j),fun v ↦ ?_⟩
  have hh := σ.map_lie H j.val
  rw [he j,map_smul,LieRing.of_associative_ring_bracket] at hh
  rw [Complex.ofReal_natCast]
  exact LinearMap.congr_fun hh.symm v

/-- The images of the two spanning sets span the same space of operators.

Blueprint: harish_chandra.iwasawa_grading
-/
theorem IsIwasawa.action_span (σ : g →ₗ⁅ℂ⁆ End ℂ V) :
    Submodule.span ℂ (Set.range (σ.comp i)) = Submodule.span ℂ (σ '' (B : Set g)) := by
  have hh := congrArg (Submodule.map σ.toLinearMap) h.span
  rw [Submodule.map_span,Submodule.map_span,← Set.range_comp] at hh
  exact hh

/-- The root vectors suffice in all degrees.

Blueprint: harish_chandra.iwasawa_grading
-/
theorem IsIwasawa.powers (σ : g →ₗ⁅ℂ⁆ End ℂ V) :
    Jacquet.power (Set.range (σ.comp i)) = Jacquet.power (σ '' (B : Set g)) :=
  Jacquet.power_eq_of_span (h.action_span σ)

end Langlands.HarishChandra.Osborne
