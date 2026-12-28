import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactCurveDerivative
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.SmallExponentialCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm

/-! # The differential and short paths on the compact real form -/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Langlands.RealCoveringGroups

open HarishChandra.Jacquet

variable {E H C K J : Type*} [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group C] [TopologicalSpace C] [ChartedSpace H C] [LieGroup I ∞ C]
  [BoundarylessManifold I C] [T2Space C] [CompactSpace C]
  [Group K] {G : ComplexAffineGroup K} {r : C →* K}

private def derivativeAtPoint (G : ComplexAffineGroup K) (k : K) (f : G.Coord) :
    G.Lie →ₗ[ℂ] ℂ where
  toFun D := G.point k (D.val f)
  map_add' D T := map_add (G.point k) (D.val f) (T.val f)
  map_smul' z D := map_smul (G.point k) z (D.val f)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The compact directions follow from ordinary paths on the compact Lie group.

Blueprint: unitary_shimura.compact_lie_paths
-/
theorem IsCompactRealForm.compact_directions (h : IsCompactRealForm I G r)
    (Y : J → GroupLieAlgebra I C) (hy : Submodule.span ℝ (Set.range Y) = ⊤)
    (Z : J → G.Lie)
    (hd : ∀ j f, G.tangent (Z j) f = mfderiv I 𝓘(ℝ, ℂ) (fun k ↦ G.point (r k) f) 1 (Y j)) :
    CompactDirections (compactRestriction (G := G) r (fun f ↦ (h.smooth f).continuous))
      1 (fun j ↦ (Z j).val) := by
  constructor
  · intro k j
    refine ⟨fun t ↦ k * lieGroupExp (I := I) (t • Y j),by simp [lieGroupExp_zero],fun f ↦ ?_⟩
    have ht := h.exponential_derivative (Y j) (Z j) (hd j) k 0 f
    rw [zero_smul,lieGroupExp_zero,mul_one] at ht
    exact ht
  intro U hu δ hδ
  filter_upwards [small_exponential_coordinates Y hy hu hδ] with k hk
  obtain ⟨X,a,hx,ha,hb,hp⟩ := hk
  let D := ∑ j, (a j : ℂ) • Z j
  have hv (k f) : G.point k (D.val f) = ∑ j, (a j : ℂ) * G.point k ((Z j).val f) := by
    change derivativeAtPoint G k f D = _
    unfold D
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    rfl
  have ht (f) : G.tangent D f = mfderiv I 𝓘(ℝ, ℂ) (fun k ↦ G.point (r k) f) 1 X := by
    have hh := hv 1 f
    rw [G.point_one] at hh
    change G.tangent D f = ∑ j, (a j : ℂ) * G.tangent (Z j) f at hh
    rw [hh,← ha,map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hd,map_smul,Complex.real_smul]
  refine ⟨fun t ↦ lieGroupExp (I := I) (t • X),fun _ j ↦ (a j : ℂ),
    by simp [lieGroupExp_zero],by simp [hx],fun t hte ↦
      ⟨hp t hte,by simpa only [Complex.norm_real] using hb,fun f ↦ ?_⟩⟩
  have h₁ := h.exponential_derivative X D ht 1 t f
  simp only [one_mul,hv] at h₁
  exact h₁

end Langlands.RealCoveringGroups
