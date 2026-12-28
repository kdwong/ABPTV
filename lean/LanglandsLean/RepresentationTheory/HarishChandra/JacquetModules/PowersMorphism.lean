import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEstimate

/-! # Images of the powers of a family of operators -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X : ι → End ℂ V} {Y : ι → End ℂ W} {f : V →ₗ[ℂ] W}

/-- An intertwining map preserves each power.

Blueprint: harish_chandra.powers_morphism
-/
theorem map_power_range_le (h : ∀ i v, f (X i v) = Y i (f v)) (d : ℕ) :
    (power (Set.range X) d).map f ≤ power (Set.range Y) d := by
  apply Submodule.map_le_iff_le_comap.mpr
  simpa only [Set.image_univ] using map_power (R := Set.univ) h d

/-- A surjective intertwining map is surjective on each power.

Blueprint: harish_chandra.powers_morphism
-/
theorem map_power_eq (h : ∀ i v, f (X i v) = Y i (f v)) (hf : Function.Surjective f) (d : ℕ) :
    (power (Set.range X) d).map f = power (Set.range Y) d := by
  refine le_antisymm (map_power_range_le h d) ?_
  induction d with
  | zero => rw [power,power,Submodule.map_top,LinearMap.range_eq_top.mpr hf]
  | succ d ih =>
    refine power_le ?_
    rintro _ ⟨i,rfl⟩ v hv
    obtain ⟨w,hw,rfl⟩ := ih hv
    exact ⟨_,apply_mem (Set.mem_range_self i) hw,h i w⟩

end Langlands.HarishChandra.Jacquet
