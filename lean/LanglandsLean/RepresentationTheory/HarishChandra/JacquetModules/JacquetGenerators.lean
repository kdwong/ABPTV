import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetProjection
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetAction
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Finiteness.Basic

/-! # The Levi action on the nilradical filtration -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) {R : Set g}

/-- Conjugation carrying the generators into the same family preserves every level.

Blueprint: harish_chandra.jacquet_generators
-/
theorem group_stable (T : End ℂ V)
    (h : ∀ Y ∈ R, ∃ Y' ∈ R, ∀ v, T (σ Y v) = σ Y' (T v))
    (n : ℕ) : power (σ '' R) n ≤ (power (σ '' R) n).comap T := by
  induction n with
  | zero => rw [power]; exact fun _ _ ↦ Submodule.mem_top
  | succ n ih =>
    apply power_le
    rintro _ ⟨Y,hY,rfl⟩ v hv
    obtain ⟨Y',hY',he⟩ := h Y hY
    change T (σ Y v) ∈ power (σ '' R) (n+1)
    rw [he]
    exact apply_mem (Set.mem_image_of_mem σ hY') (ih hv)

/-- The Lie normalizer preserves the filtration as well.

Blueprint: harish_chandra.jacquet_generators
-/
theorem lie_stable (X : g) (h : ∀ Y ∈ R, ⁅X,Y⁆ ∈ R)
    (n : ℕ) : power (σ '' R) n ≤ (power (σ '' R) n).comap (σ X) := by
  refine stable _ ?_ n
  rintro _ ⟨Y,hY,rfl⟩
  exact Submodule.subset_span ⟨_, h Y hY, by rw [σ.map_lie, Ring.lie_def]⟩

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {A : End ℂ V} {N : Set (End ℂ V)} {χ : ℂ} {q : V →ₗ[ℂ] W}
  (ha : ∀ n, power N n ≤ (power N n).comap A)
  (hq : ∀ v, q (A v) = χ • q v) (p : ℕ → Polynomial ℂ)
  (hp : ∀ n, (p n).eval χ = 1)
  (hk : ∀ n v, q v = 0 → aeval A (p n) v ∈ power N n)
  (h₁ : power N 1 ≤ LinearMap.ker q)

include hq hp hk h₁

/-- Every leading vector comes from the original module.

Blueprint: harish_chandra.jacquet_generators
-/
theorem project_surjective (z : weightSpace ha χ) :
    ∃ v, project hq p hp hk v = z.val := by
  obtain ⟨v, hv⟩ := (power N 1).mkQ_surjective (component N 1 z.val)
  refine ⟨v, (unique_weight ha hq p hp hk z.property fun w hw ↦ ?_).symm⟩
  have he : q (w-v) = 0 := h₁ ((Submodule.Quotient.eq _).mp (hw.trans hv.symm))
  rwa [map_sub, sub_eq_zero] at he

/-- The orbit of an extremal vector in the completion is finite dimensional
for any locally finite action commuting with the grading and preserving the powers.

Blueprint: harish_chandra.jacquet_generators
-/
theorem weight_finite {H : Type*} (T : H → End ℂ V)
    (ht : ∀ k v, T k (A v) = A (T k v))
    (hs : ∀ k n, power N n ≤ (power N n).comap (T k))
    (hf : ∀ v, ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ k, T k v ∈ U)
    (z : weightSpace ha χ) :
    ∃ U : Submodule ℂ (completion N), Module.Finite ℂ U ∧
      ∀ k, ∃ y ∈ U, y ∈ weightSpace ha χ ∧ Acts (T k) z.val y := by
  obtain ⟨v, hv⟩ := project_surjective ha hq p hp hk h₁ z
  obtain ⟨U, hu, hU⟩ := hf v
  refine ⟨U.map (project hq p hp hk), Module.Finite.map _ _, fun k ↦
    ⟨_, ⟨_, hU k, rfl⟩, project_weight ha hq p hp hk _, ?_⟩⟩
  rw [← hv]
  exact project_action hq p hp hk (ht k) (hs k) v

end Langlands.HarishChandra.Jacquet
