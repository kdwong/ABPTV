import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower

/-! # Completion along the nilradical -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable (N : Set (End ℂ V))

/-- The inverse limit of the ordinary quotients by powers of the
nilradical, before taking any finite or torsion part.

Blueprint: harish_chandra.jacquet_completion
-/
def completion : Submodule ℂ ((n : ℕ) → V ⧸ power N n) where
  carrier := {x | ∀ i j (h : i ≤ j), Submodule.factor (antitone N h) (x j) = x i}
  zero_mem' := fun i j h ↦ map_zero _
  add_mem' := fun {x y} hx hy i j h ↦ by
    rw [Pi.add_apply, Pi.add_apply, map_add, hx i j h, hy i j h]
  smul_mem' := fun c x hx i j h ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx i j h]

/-- Projection to the quotient of degree n.

Blueprint: harish_chandra.jacquet_completion
-/
def component (n : ℕ) : completion N →ₗ[ℂ] V ⧸ power N n :=
  (LinearMap.proj n).comp (completion N).subtype

variable {N}

/-- Equality in the completion is checked on all truncations.

Blueprint: harish_chandra.jacquet_completion
-/
theorem ext {x y : completion N} (h : ∀ n, component N n x = component N n y) : x = y :=
  Subtype.ext (funext h)

/-- Transition between two truncations.

Blueprint: harish_chandra.jacquet_completion
-/
theorem compatible (x : completion N) {i j : ℕ} (h : i ≤ j) :
    Submodule.factor (antitone N h) (component N j x) = component N i x :=
  x.property i j h

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (a : ∀ n, W →ₗ[ℂ] V ⧸ power N n)
  (ha : ∀ i j (h : i ≤ j) w, Submodule.factor (antitone N h) (a j w) = a i w)

/-- A compatible family of linear maps determines a map to the completion.

Blueprint: harish_chandra.jacquet_completion
-/
def of_maps (ha : ∀ i j (h : i ≤ j) w, Submodule.factor (antitone N h) (a j w) = a i w) : W →ₗ[ℂ] completion N :=
  (LinearMap.pi a).codRestrict (completion N) fun w i j h ↦ ha i j h w

/-- The resulting map has the given components.

Blueprint: harish_chandra.jacquet_completion
-/
theorem component_of_maps (n : ℕ) (w : W) : component N n (of_maps a ha w) = a n w := rfl

end Langlands.HarishChandra.Jacquet
