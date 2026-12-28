import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.NegativeCoordinates
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Signed coordinates from a complementary subspace -/

noncomputable section

open Module
open scoped Classical

namespace Langlands.HarishChandra

variable {V J : Type*} [AddCommGroup V] [Module ℂ V] [Fintype J]
  (U : Submodule ℂ V) (Z : J → V)

/-- A basis complementary to a subspace gives the signed coordinates.

Blueprint: harish_chandra.complement_coordinates
-/
theorem complement_coordinates (hs : IsCompl U (Submodule.span ℂ (Set.range Z)))
    (hi : LinearIndependent ℂ Z) :
    ∃ r : J → Dual ℂ V, ∀ X (c : J → ℂ),
      X + ∑ j, c j • Z j ∈ U ↔ ∀ j, r j X = c j := by
  apply negative_coordinates
  · intro X
    have hX : X ∈ U ⊔ Submodule.span ℂ (Set.range Z) := by rw [hs.sup_eq_top]; trivial
    obtain ⟨Y,hy,W,hw,rfl⟩ := Submodule.mem_sup.mp hX
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    refine ⟨-c,?_⟩
    simpa only [Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,add_neg_cancel_right] using hy
  · intro c hc
    have hw : ∑ j, c j • Z j ∈ Submodule.span ℂ (Set.range Z) :=
      (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c,rfl⟩
    have hz := Submodule.disjoint_def.mp hs.disjoint _ hc hw
    exact funext (Fintype.linearIndependent_iff.mp hi c hz)

/-- Lifts of the negative basis are dual to the coordinate functionals.

Blueprint: harish_chandra.complement_coordinates
-/
theorem negative_coordinates_dual {r : J → Dual ℂ V}
    (hr : ∀ X (c : J → ℂ), X + ∑ j, c j • Z j ∈ U ↔ ∀ j, r j X = c j)
    {T : J → V} (ht : ∀ i, T i + Z i ∈ U) (i j : J) :
    r j (T i) = if i = j then 1 else 0 := by
  refine (hr (T i) (fun k ↦ if i = k then 1 else 0)).mp ?_ j
  simpa [ite_smul] using ht i

end Langlands.HarishChandra
