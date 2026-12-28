import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalTraceSum
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart
import Mathlib.Algebra.Lie.Normalizer

/-! # The normalizer in the Levi of a nonnegative minimal direction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e p} {B : Splitting e q}

variable {m : Type*} [LieRing m] [LieAlgebra ℂ m]

set_option maxHeartbeats 1500000 in
/-- In a minimal refinement every nonnegative direction has a normalizing Levi projection.

Blueprint: harish_chandra.nonnegative_projection
-/
theorem Opposite.nonnegative_projection (ho : Opposite A B a)
    (D : g) (i : m →ₗ⁅ℂ⁆ l) {N : Set l}
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ N)
    (hp : positivePart D = Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N))
    (hc : ∀ Y : g, ⁅D,Y⁆ = 0 → ⁅e.b a,Y⁆ = 0)
    {X : g} {r : ℝ} (hr : 0 ≤ r) (hX : ⁅D,X⁆ = (r : ℂ) • X) :
    ∃ Y, A.j Y = X ∧ A.r Y ∈ i.range.normalizer := by
  have he : positivePart D =
      LinearMap.range (A.j.toLinearMap.comp A.r.ker.toSubmodule.subtype) ⊔
        LinearMap.range (e.b.toLinearMap.comp i.toLinearMap) := by
    rw [hp,Submodule.span_union,← ho.radical_range,
      show e.b '' N = e.b.toLinearMap '' N from rfl,← Submodule.map_span,← hi,
      show Set.range i = (LinearMap.range i.toLinearMap : Set l) from rfl,Submodule.span_eq,
      LinearMap.range_comp,LinearMap.range_comp]
  have hl (V) (hv : V ∈ positivePart D) : ∃ Y, A.j Y = V ∧ A.r Y ∈ i.range := by
    rw [he] at hv
    obtain ⟨_,⟨Y,rfl⟩,_,⟨Z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    have hy : A.r Y.val = 0 := Y.property
    refine ⟨Y.val + A.t (i Z),by rw [map_add,A.jt];rfl,?_⟩
    rw [map_add,hy,A.rt,zero_add]
    exact ⟨Z,rfl⟩
  rcases hr.eq_or_lt with h | h
  · rw [← h,Complex.ofReal_zero,zero_smul] at hX
    obtain ⟨Z,rfl⟩ := (ho.centralizer X).mp (hc X hX)
    refine ⟨A.t Z,A.jt Z,?_⟩
    rw [A.rt,LieSubalgebra.mem_normalizer_iff]
    rintro _ ⟨v,rfl⟩
    have hm : e.b (i v) ∈ positivePart D := by
      rw [he]
      exact Submodule.mem_sup_right ⟨v,rfl⟩
    obtain ⟨Y,hy,hY⟩ := hl _ (positivePart_lie (Or.inl hX) hm)
    have heq : Y = A.t ⁅Z,i v⁆ := A.injective (by rw [hy,A.jt,e.b.map_lie])
    rwa [heq,A.rt] at hY
  obtain ⟨Y,hY,hy⟩ := hl X (Submodule.subset_span ⟨r,h,hX⟩)
  exact ⟨Y,hY,(i.range.mem_normalizer_iff _).mpr fun _ hz ↦ i.range.lie_mem hy hz⟩

end Langlands.HarishChandra.Parabolic
