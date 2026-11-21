import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactProductComparison

/-! Identification of the covering compact subgroup using a normalized
short half turn and a normalized long full turn. -/

noncomputable section

open RealCoveringGroup

namespace Langlands.RealCoveringGroups

variable {A B L R E K : Type*}
  [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group L] [TopologicalSpace L] [PreconnectedSpace L] [CompactSpace L]
  [Group R] [TopologicalSpace R] [CompactSpace R]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [PathConnectedSpace E] [T2Space E]
  [Group K]

/-- A short half turn and a long full turn distinguish the scalar
endpoints of a compact product. Their projections to the original
linear group distinguish the first scalar from the diagonal scalar. -/
theorem exists_compactCover_equiv_of_short_and_long_turns
    (SL : AlgebraicDoubleCover A L) (SR : AlgebraicDoubleCover B R)
    (hSL : IsCoveringMap (SL.proj : L → A)) (hSR : IsCoveringMap (SR.proj : R → B))
    (p : E →* A × B) (hp : IsCoveringMap (p : E → A × B))
    (q : E →* K) (z : E) (hz : z ≠ 1) (hqz : q z = 1)
    (fL : L →* E) (fR : R →* E) (hfL : Continuous fL) (hfR : Continuous fR)
    (heL : ∀ x, p (fL x) = (SL.proj x, 1)) (heR : ∀ y, p (fR y) = (1, SR.proj y))
    (uₛ uₗ : ℝ → L × R) (vₛ vₗ : ℝ → E)
    (huₛ : Continuous uₛ) (huₗ : Continuous uₗ) (hvₛ : Continuous vₛ) (hvₗ : Continuous vₗ)
    (huₛ₀ : uₛ 0 = 1) (huₗ₀ : uₗ 0 = 1) (hvₛ₀ : vₛ 0 = 1) (hvₗ₀ : vₗ 0 = 1)
    (hₛ : ∀ t, p (vₛ t) = (SL.proj (uₛ t).1, SR.proj (uₛ t).2))
    (hₗ : ∀ t, p (vₗ t) = (SL.proj (uₗ t).1, SR.proj (uₗ t).2))
    (huₛπ : uₛ Real.pi = (SL.z, 1)) (huₗπ : uₗ (2 * Real.pi) = (SL.z, SR.z))
    (hvₛπ : q (vₛ Real.pi) ≠ 1) (hvₗπ : vₗ (2 * Real.pi) = z) :
    ∃ e : (L × R) ≃ₜ* E,
      (∀ x, p (e x) = (SL.proj x.1, SR.proj x.2)) ∧
      e (SL.z, 1) = vₛ Real.pi ∧ e (SL.z, SR.z) = z := by
  have compare (u : ℝ → L × R) (v : ℝ → E) (hu : Continuous u) (hv : Continuous v)
      (hu₀ : u 0 = 1) (hv₀ : v 0 = 1)
      (h : ∀ t, p (v t) = (SL.proj (u t).1, SR.proj (u t).2)) (t : ℝ) :
      fL (u t).1 * fR (u t).2 = v t := by
    let f (t : ℝ) := fL (u t).1 * fR (u t).2
    have hf : Continuous f := (hfL.comp (continuous_fst.comp hu)).mul
      (hfR.comp (continuous_snd.comp hu))
    have he : (p : E → A × B) ∘ f = p ∘ v := by
      funext y
      change p (fL (u y).1 * fR (u y).2) = p (v y)
      rw [map_mul, heL, heR, h]
      ext <;> simp
    exact congrFun (hp.eq_of_comp_eq hf hv he 0 (by simp [f, hu₀, hv₀])) t
  have hshort : fL SL.z = vₛ Real.pi := by
    simpa only [huₛπ, map_one, mul_one] using compare uₛ vₛ huₛ hvₛ huₛ₀ hvₛ₀ hₛ Real.pi
  have hlong : fL SL.z * fR SR.z = z := by
    simpa only [huₗπ, hvₗπ] using compare uₗ vₗ huₗ hvₗ huₗ₀ hvₗ₀ hₗ (2 * Real.pi)
  have hfirst : fL SL.z ≠ 1 := fun h ↦ hvₛπ (by rw [← hshort, h, map_one])
  have hdiag : fL SL.z * fR SR.z ≠ 1 := hlong ▸ hz
  have hdiff : fL SL.z ≠ fL SL.z * fR SR.z := by
    rw [hlong, hshort]
    exact fun h ↦ hvₛπ ((congrArg q h).trans hqz)
  obtain ⟨e, he, hep⟩ := exists_compactCover_equiv_of_distinct_scalar_endpoints SL SR hSL hSR
    p hp fL fR hfL hfR heL heR hfirst hdiag hdiff
  exact ⟨e, hep, by rw [he, map_one, mul_one, hshort], (he _ _).trans hlong⟩

end Langlands.RealCoveringGroups
