import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetLifting

/-! # Continuous extension of operators in the nilradical filtration -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {A : End ℂ V} {N : Set (End ℂ V)} {χ : ℂ} {q : V →ₗ[ℂ] W}

/-- The continuous extension of T takes x to y. Every output level
is determined by a sufficiently high input level.

Blueprint: harish_chandra.jacquet_action
-/
def Acts (T : End ℂ V) (x y : completion N) : Prop :=
  ∀ n, ∃ m, ∀ v, (power N m).mkQ v = component N m x →
    (power N n).mkQ (T v) = component N n y

namespace Acts

variable {T : End ℂ V} {x x' y y' : completion N}

private theorem higher {n m : ℕ} (h : n ≤ m) {v : V}
    (hv : (power N m).mkQ v = component N m x) :
    (power N n).mkQ v = component N n x := by
  rw [← compatible x h, ← hv, Submodule.factor_mk]

/-- Uniqueness of the action of a continuous operator.

Blueprint: harish_chandra.jacquet_action
-/
theorem unique (h : Acts T x y) (h' : Acts T x y') : y = y' := by
  refine ext fun n ↦ ?_
  obtain ⟨m, hm⟩ := h n
  obtain ⟨k, hk⟩ := h' n
  obtain ⟨v,hv⟩ := (power N (max m k)).mkQ_surjective (component N _ x)
  exact (hm v (higher (le_max_left _ _) hv)).symm.trans (hk v (higher (le_max_right _ _) hv))

private theorem from_one {n m : ℕ}
    (h : ∀ v, (power N m).mkQ v = component N m x →
      (power N n).mkQ (T v) = component N n y)
    {v w : V} (he : (power N m).mkQ v = (power N m).mkQ w) :
    (power N n).mkQ (T v) = (power N n).mkQ (T w) := by
  obtain ⟨u,hu⟩ := (power N m).mkQ_surjective (component N _ x)
  have ht := h (u + (v-w)) (by rw [map_add, map_sub, he, sub_self, add_zero, hu])
  rw [map_add, map_sub, map_add, map_sub, h u hu, add_eq_left, sub_eq_zero] at ht
  exact ht

/-- Linear combinations under a fixed continuous operator.

Blueprint: harish_chandra.jacquet_action
-/
theorem add (h : Acts T x y) (h' : Acts T x' y') : Acts T (x+x') (y+y') := by
  intro n
  obtain ⟨m, hm⟩ := h n
  obtain ⟨k, hk⟩ := h' n
  refine ⟨max m k, fun v hv ↦ ?_⟩
  obtain ⟨u,hu⟩ := (power N (max m k)).mkQ_surjective (component N _ x)
  have hv' : (power N (max m k)).mkQ (v-u) = component N _ x' := by
    rw [map_sub, hv, hu, map_add, add_sub_cancel_left]
  have he := hk (v-u) (higher (le_max_right _ _) hv')
  rw [map_sub, map_sub, hm _ (higher (le_max_left _ _) hu)] at he
  rw [map_add]
  exact sub_eq_iff_eq_add'.mp he

/-- Compatibility with multiplication by a scalar.

Blueprint: harish_chandra.jacquet_action
-/
theorem smul (h : Acts T x y) (c : ℂ) : Acts T (c • x) (c • y) := by
  intro n
  obtain ⟨m, hm⟩ := h n
  obtain ⟨u,hu⟩ := (power N m).mkQ_surjective (component N _ x)
  refine ⟨m, fun v hv ↦ ?_⟩
  rw [from_one hm (w := c • u) (by rw [hv, map_smul, map_smul, hu]),
    map_smul, map_smul, hm _ hu, map_smul]

/-- The graph contains the origin as soon as it is nonempty.

Blueprint: harish_chandra.jacquet_action
-/
theorem zero (h : Acts T x y) : Acts T (0 : completion N) 0 := by
  simpa only [zero_smul] using h.smul 0

end Acts

variable (hq : ∀ v, q (A v) = χ • q v) (p : ℕ → Polynomial ℂ)
  (hp : ∀ n, (p n).eval χ = 1)
  (hk : ∀ n v, q v = 0 → aeval A (p n) v ∈ power N n)

include hq hp hk

/-- Operators commuting with the grading and preserving the filtration
commute with the projection to the leading term.

Blueprint: harish_chandra.jacquet_action
-/
theorem project_action {T : End ℂ V} (ht : ∀ v, T (A v) = A (T v))
    (hs : ∀ n, power N n ≤ (power N n).comap T) (v : V) :
    Acts T (project hq p hp hk v) (project hq p hp hk (T v)) := by
  refine fun n ↦ ⟨n, fun w hw ↦ ?_⟩
  rw [project_component] at hw ⊢
  apply (Submodule.Quotient.eq _).mpr
  rw [← polynomial_intertwine ht, ← map_sub]
  exact hs n ((Submodule.Quotient.eq _).mp hw)

end Langlands.HarishChandra.Jacquet
