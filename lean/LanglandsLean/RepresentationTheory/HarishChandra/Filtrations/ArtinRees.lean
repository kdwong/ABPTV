import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.ReesNilpotent
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.ReesGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.OperatorNoetherian

/-! # Artin–Rees containment for the nilradical filtration -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V u : Type*} [AddCommGroup V] [Module ℂ V] [LieRing u] [LieAlgebra ℂ u]
  (W : ℕ → Submodule ℂ V)

private def layers (c : ℕ) : Submodule ℂ (ℕ → V) where
  carrier := {f | ∀ n, f n ∈ W (n-c)}
  zero_mem' := fun _ ↦ (W _).zero_mem
  add_mem' := fun hf hg n ↦ (W _).add_mem (hf n) (hg n)
  smul_mem' := fun a _ hf n ↦ (W _).smul_mem a (hf n)

private theorem layers_stable (σ : u →ₗ⁅ℂ⁆ End ℂ V)
    (hw : Antitone W) (h : ∀ n X, W n ≤ (W (n+1)).comap (σ X))
    (c : ℕ) (T : End ℂ (ℕ → V)) (ht : T ∈ reesGenerators σ) :
    layers W c ≤ (layers W c).comap T := by
  intro f hf n
  rcases ht with ⟨_,⟨X,rfl⟩,rfl⟩|⟨_,⟨X,rfl⟩,rfl⟩
  · change (if 0 ≤ n then σ X (f (n-0)) else 0) ∈ W (n-c)
    rw [if_pos (Nat.zero_le _), Nat.sub_zero]
    exact hw (Nat.le_succ _) (h _ X (hf n))
  · change (if 1 ≤ n then σ X (f (n-1)) else 0) ∈ W (n-c)
    split
    · exact hw (show n-c ≤ n-1-c+1 by omega) (h _ X (hf (n-1)))
    · exact Submodule.zero_mem _

/-- The filtration induced on a submodule by the ambient powers
is cofinal with its own powers. More generally any filtration
advanced by all nilpotent Lie generators can be used on the right.

Blueprint: harish_chandra.artin_rees
-/
theorem artin_rees [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
    (σ : u →ₗ⁅ℂ⁆ End ℂ V) {S : Set V} (hs : S.Finite)
    (hg : ∀ U : Submodule ℂ V, S ⊆ U → (∀ X, U ≤ U.comap (σ X)) → U = ⊤)
    (hw : Antitone W) (h : ∀ n X, W n ≤ (W (n+1)).comap (σ X)) :
    ∃ c : ℕ, ∀ s, W 0 ⊓ power (Set.range σ) (s+c) ≤ W s := by
  have hm : Monotone (layers W) := fun _ _ he _ hv n ↦ hw (Nat.sub_le_sub_left he n) (hv n)
  let δ := LinearMap.single ℂ (fun _ : ℕ ↦ V)
  obtain ⟨c,hc⟩ := stabilizes (finite_rees σ) (hs.image (δ 0)) hm (layers_stable W σ hw h)
  refine ⟨c, fun s v hv ↦ ?_⟩
  have hh : δ (s+c) v ∈ layers W c := by
    refine hc (s+c) (Nat.le_add_left _ _) _ (fun U hU hT ↦
      rees_generation σ hg U hU hT _ hv.2) ?_
    intro n
    change (Pi.single (s+c) v : ℕ → V) n ∈ W (n-(s+c))
    by_cases hn : n = s+c
    · rw [hn, Pi.single_eq_same, Nat.sub_self]
      exact hv.1
    · rw [Pi.single_eq_of_ne hn]
      exact Submodule.zero_mem _
  have he : (Pi.single (s+c) v : ℕ → V) (s+c) ∈ W (s+c-c) := hh (s+c)
  rwa [Pi.single_eq_same, Nat.add_sub_cancel] at he

end Langlands.HarishChandra.Jacquet
