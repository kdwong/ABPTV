import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower

/-! # Positive generators of the nilradical of a split parabolic -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The positive homogeneous elements of the nilradical in the ambient Lie algebra.

Blueprint: harish_chandra.jacquet_roots
-/
def Splitting.positiveDirections (A : Splitting e p) (a : l) : Set g :=
  A.j '' {Y : p | A.r Y = 0 ∧ ∃ c : ℝ, 0 < c ∧ ⁅A.t a,Y⁆ = (c : ℂ) • Y}

/-- The common Levi inclusion gives the grading in the ambient algebra.

Blueprint: harish_chandra.jacquet_roots
-/
theorem Splitting.positive_eigen (A : Splitting e p) (a : l) :
    ∀ Y ∈ A.positiveDirections a, ∃ c : ℝ, 0 < c ∧ ⁅e.b a,Y⁆ = (c : ℂ) • Y := by
  rintro _ ⟨Y, ⟨_,c,hc,he⟩, rfl⟩
  exact ⟨c, hc, by rw [← A.jt, ← A.j.map_lie, he, map_smul]⟩

/-- Stability under the full compact Levi group.

Blueprint: harish_chandra.jacquet_roots
-/
theorem Splitting.positive_compact (A : Splitting e p) (hf : ∀ h, Q.adjoint h a = a) (k : H) :
    ∀ Y ∈ A.positiveDirections a, P.adjoint (e.i k) Y ∈ A.positiveDirections a := by
  rintro _ ⟨Y, ⟨hy,c,hc,he⟩, rfl⟩
  obtain ⟨W,hw,hr⟩ := A.stable k Y
  refine ⟨W, ⟨by rw [hr, hy, map_zero], c, hc, A.injective ?_⟩, hw⟩
  have ha : P.adjoint (e.i k) (A.j (A.t a)) = A.j (A.t a) := by
    rw [A.jt, e.equivariant, hf]
  rw [A.j.map_lie, map_smul, hw, ← ha, ← P.map_lie, ← A.j.map_lie, he, map_smul, map_smul]

/-- Infinitesimal stability under the full Levi algebra.

Blueprint: harish_chandra.jacquet_roots
-/
theorem Splitting.positive_levi (A : Splitting e p) (ha : ∀ Z : l, ⁅a,Z⁆ = 0) (Z : l) :
    ∀ Y ∈ A.positiveDirections a, ⁅e.b Z,Y⁆ ∈ A.positiveDirections a := by
  rintro _ ⟨Y, ⟨hy,c,hc,he⟩, rfl⟩
  refine ⟨⁅A.t Z, Y⁆, ⟨by rw [A.r.map_lie, hy, lie_zero], c, hc, ?_⟩,
    by rw [A.j.map_lie, A.jt]⟩
  rw [leibniz_lie, ← A.t.map_lie, ha, map_zero, zero_lie, zero_add, he, lie_smul]

/-- Powers computed using these generators agree with the ordinary powers
of the action of the nilradical.

Blueprint: harish_chandra.jacquet_roots
-/
theorem Opposite.filtration_eq (h : Opposite A B a) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Jacquet.power (σ '' A.positiveDirections a) =
      Jacquet.power (σ '' (A.j '' {Y | A.r Y = 0})) := by
  apply Jacquet.power_eq_of_span
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono (Set.image_mono fun _ hy ↦ hy.1))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨Y,hY,rfl⟩, rfl⟩
    have hy := h.positive (show Y ∈ LinearMap.ker A.r.toLinearMap from hY)
    clear hY
    induction hy using Submodule.span_induction with
    | mem y h => exact Submodule.subset_span ⟨_, ⟨y,h,rfl⟩,rfl⟩
    | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | smul c y _ hy => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hy

end Langlands.HarishChandra.Parabolic
