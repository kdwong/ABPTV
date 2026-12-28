import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizeExtension

/-! # Relative scalar equations after normalization of a form -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : End ℂ V}
  {U L : Submodule ℂ V} {f g : Dual ℂ V} {μ : ℂ}
  (he : ∀ v ∈ U, g v = f v)

include he

/-- The relative eigenvalue equation holds on the sum with a stable power.

Blueprint: harish_chandra.relative_relations
-/
theorem relative_relation (hL : ∀ v ∈ L, g v = 0)
    (ha : U ≤ U.comap A) (hl : L ≤ L.comap A)
    (hf : ∀ v ∈ U, f (A v) = μ • f v) :
    ∀ v ∈ U ⊔ L, g (A v) = μ • g v := by
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add,map_add,map_add,he x hx,he _ (ha hx),hL _ (hl hy),hL y hy,
    add_zero,add_zero,hf x hx]

/-- An equation on the whole space survives on a direction with image in the kernel.

Blueprint: harish_chandra.relative_relations
-/
theorem relative_radical (ha : ∀ v, A v ∈ U) (hf : ∀ v, f (A v) = 0) :
    ∀ v, g (A v) = 0 := fun v ↦ (he _ (ha v)).trans (hf v)

/-- A nilradical direction raises the order by one.

Blueprint: harish_chandra.relative_relations
-/
theorem relative_next {N : Set (End ℂ V)} {j : ℕ} (hA : A ∈ N)
    (hL : ∀ v ∈ power N (j+1), g v = 0) (ha : U ≤ U.comap A)
    (hf : ∀ v ∈ U, f (A v) = 0) :
    ∀ v ∈ U ⊔ power N j, g (A v) = 0 := by
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add,map_add,he _ (ha hx),hf x hx,hL _ (apply_mem hA hy),add_zero]

end Langlands.HarishChandra.Jacquet
