import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.TransposeSkew
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDualMetric
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactForm

/-! # Positivity for every finite rational representation of the compact group -/

noncomputable section

open Module Langlands.RealCoveringGroups MeasureTheory

namespace Langlands.HarishChandra.Jacquet

variable {K J V : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {ρ : Representation ℂ K V} (h : G.IsRational ρ)

include h

set_option maxHeartbeats 900000 in
/-- The invariant inner product makes every transposed compact action skew.

Blueprint: harish_chandra.compact_positive
-/
theorem CompactRealForm.skew_transposes [Module.Finite ℂ V] :
    ∃ B : InnerProductSpace.Core ℝ (Dual ℝ V),
      (∀ (k : M.L) x y,
       let T := ((ρ (M.a k)).restrictScalars ℝ).dualMap
       B.inner (T x) (T y) = B.inner x y) ∧
      ∀ i x y,
      B.inner x (((compactDifferential h (Z i)).restrictScalars ℝ).dualMap y) =
      -B.inner (((compactDifferential h (Z i)).restrictScalars ℝ).dualMap x) y := by
  have : Module.Finite ℝ V := Module.Finite.trans ℂ V
  obtain ⟨B,hB⟩ := M.dual_metric h
  refine ⟨B,hB,fun i ↦ ?_⟩
  obtain ⟨γ,hγ,hd⟩ := M.tangent_real h i
  exact transpose_skew B (fun t ↦ (ρ (M.a (γ t))).restrictScalars ℝ)
    ((compactDifferential h (Z i)).restrictScalars ℝ)
    (by rw [hγ,map_one,map_one]; rfl) hd (fun t ↦ hB (γ t))

open scoped Classical

omit h in
/-- Orthogonal transformation of the compact directions and the real form suffice.

Blueprint: harish_chandra.compact_positive
-/
theorem CompactRealForm.compact_form {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    {P : HarishChandraPair K g} {z : J → P.group.Lie}
    (N : CompactRealForm P.group z)
    (ho : ∀ k : K, ∃ U : J → J → ℂ,
      (∀ j l, (∑ i, U i j * U i l) = if j = l then 1 else 0) ∧
      ∀ i, P.adjoint k (P.embedding (z i)) = ∑ j, U i j • P.embedding (z j)) :
    Casimir.IsCompactForm P z := by
  refine ⟨ho,?_⟩
  intro W _ _ _ _ _ π hπ
  obtain ⟨B,_,hs⟩ := N.skew_transposes hπ
  exact ⟨B,hs⟩

end Langlands.HarishChandra.Jacquet
