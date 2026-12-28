import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactTypeLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothRepresentationRestriction

/-! # The spectral level of the restricted compact representation -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The imaginary differential of a pullback along a smooth homomorphism,
evaluated on a curve tangent, is the differential on the image curve.

Blueprint: unitary_shimura.compact_type_level
-/
theorem imaginaryFiniteRepresentationDifferential_comp_eq_of_curves
    {E H E' H' K K' V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [Group K'] [TopologicalSpace K'] [ChartedSpace H' K']
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (j : K' →* K) (hj : ContMDiff I' I ∞ j)
    (γ : ℝ → K) (γ' : ℝ → K')
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγ' : ContMDiff 𝓘(ℝ, ℝ) I' ∞ γ')
    (h₀ : γ 0 = 1) (h₀' : γ' 0 = 1) (he : ∀ t, j (γ' t) = γ t) :
    imaginaryFiniteRepresentationDifferential hV (ρ.comp j) (hρ.comp j hj)
      (rootCompactGenerator (I := I') γ' h₀') =
    imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h₀) := by
  apply LinearMap.ext
  intro v
  exact imaginaryFiniteRepresentationDifferential_intertwines_of_curves
    hV hV (ρ.comp j) ρ (hρ.comp j hj) hρ γ' γ hγ' hγ h₀' h₀
    LinearMap.id (fun t v ↦ by
      change ρ (j (γ' t)) v = ρ (γ t) v
      rw [he]) v

set_option backward.isDefEq.respectTransparency false in
/-- The level bound survives restriction along a smooth homomorphism
when the prescribed subgroup rotations are the original rotations
under inclusion.

Blueprint: unitary_shimura.compact_type_level
-/
theorem hasRepresentationLevelAtMost_comp_of_restricted_rotations
    {E H E' H' K K' V ι ι' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [Group K'] [TopologicalSpace K'] [ChartedSpace H' K']
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (j : K' →* K) (hj : ContMDiff I' I ∞ j)
    (r : ι' → ι) (γ : ι → ℝ → K) (γ' : ι' → ℝ → K')
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hγ' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (γ' i))
    (h₀ : ∀ i, γ i 0 = 1) (h₀' : ∀ i, γ' i 0 = 1)
    (he : ∀ i t, j (γ' i t) = γ (r i) t)
    (c : ℝ)
    (h : HasRepresentationLevelAtMost hV ρ hρ
      (fun i ↦ rootCompactGenerator (I := I) (γ i) (h₀ i)) c) :
    HasRepresentationLevelAtMost hV (ρ.comp j) (hρ.comp j hj)
      (fun i ↦ rootCompactGenerator (I := I') (γ' i) (h₀' i)) c := by
  refine ⟨h.1, fun i z hz ↦ h.2 (r i) z ?_⟩
  have hD := imaginaryFiniteRepresentationDifferential_comp_eq_of_curves
    hV ρ hρ j hj (γ (r i)) (γ' i) (hγ (r i)) (hγ' i) (h₀ (r i)) (h₀' i) (he i)
  exact hD ▸ hz

set_option backward.isDefEq.respectTransparency false in
/-- A source rotation may map to the ambient rotation with either
orientation. The spectral norm bound still survives restriction.

Blueprint: unitary_shimura.compact_type_level
-/
theorem hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    {E H E' H' K K' V ι ι' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [Group K'] [TopologicalSpace K'] [ChartedSpace H' K']
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (j : K' →* K) (hj : ContMDiff I' I ∞ j)
    (r : ι' → ι) (γ : ι → ℝ → K) (γ' : ι' → ℝ → K')
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hγ' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (γ' i))
    (h₀ : ∀ i, γ i 0 = 1) (h₀' : ∀ i, γ' i 0 = 1)
    (he : ∀ i, (∀ t, j (γ' i t) = γ (r i) t) ∨ (∀ t, j (γ' i t) = γ (r i) (-t)))
    (c : ℝ)
    (h : HasRepresentationLevelAtMost hV ρ hρ
      (fun i ↦ rootCompactGenerator (I := I) (γ i) (h₀ i)) c) :
    HasRepresentationLevelAtMost hV (ρ.comp j) (hρ.comp j hj)
      (fun i ↦ rootCompactGenerator (I := I') (γ' i) (h₀' i)) c := by
  refine ⟨h.1, fun i z hz ↦ ?_⟩
  have transfer (δ : ℝ → K) (hδ : ContMDiff 𝓘(ℝ, ℝ) I ∞ δ)
      (hδ₀ : δ 0 = 1) (hcomp : ∀ t, j (γ' i t) = δ t) :
      (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (I := I) δ hδ₀)).HasEigenvalue z := by
    have hD := imaginaryFiniteRepresentationDifferential_comp_eq_of_curves
      hV ρ hρ j hj δ (γ' i) hδ (hγ' i) hδ₀ (h₀' i) hcomp
    exact hD ▸ hz
  rcases he i with hsame | hrev
  · exact h.2 (r i) z (transfer (γ (r i)) (hγ (r i)) (h₀ (r i)) hsame)
  · have hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t ↦ γ (r i) (-t)) :=
      (hγ (r i)).comp (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ -t) from
        contMDiff_id.neg)
    have hz' := transfer (fun t ↦ γ (r i) (-t)) hs (by simpa only [neg_zero] using h₀ (r i)) hrev
    rw [rootCompactGenerator_reverse (γ (r i)) (hγ (r i)) (h₀ (r i)),
      imaginaryFiniteRepresentationDifferential_neg] at hz'
    simpa only [norm_neg] using h.2 (r i) (-z) (Module.End.hasEigenvalue_neg_iff.mp hz')

set_option backward.isDefEq.respectTransparency false in
/-- A norm bound on the imaginary differential is invariant under
conjugation of the compact curve and reversal of its parameter.

Blueprint: unitary_shimura.compact_type_level
-/
theorem rotationSpectralNormBound_of_conjugate_time_sign
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ η : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hη : ContMDiff 𝓘(ℝ, ℝ) I ∞ η)
    (hγ₀ : γ 0 = 1) (hη₀ : η 0 = 1)
    (g : K) (u : ℝ) (hu : u = 1 ∨ u = -1) (he : ∀ t, η t = g * γ (u * t) * g⁻¹)
    (c : ℝ) (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator γ hγ₀)).HasEigenvalue z → ‖z‖ ≤ c) :
    ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator η hη₀)).HasEigenvalue z → ‖z‖ ≤ c := by
  have htransfer (δ : ℝ → K) (hδ : ContMDiff 𝓘(ℝ, ℝ) I ∞ δ) (hδ₀ : δ 0 = 1)
      (hδg : ∀ t, η t = g * δ t * g⁻¹) (z : ℂ)
      (hz : (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator η hη₀)).HasEigenvalue z) :
      (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator δ hδ₀)).HasEigenvalue z := by
    let e := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom g⁻¹)
    have ht (t : ℝ) (v : V) : e (ρ (η t) v) = ρ (δ t) (e v) := by
      change ρ g⁻¹ (ρ (η t) v) = ρ (δ t) (ρ g⁻¹ v)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hδg]
      simp [mul_assoc]
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e v) ⟨?_, ?_⟩
    · have h : e (imaginaryFiniteRepresentationDifferential hV ρ hρ
          (rootCompactGenerator η hη₀) v) =
        imaginaryFiniteRepresentationDifferential hV ρ hρ
          (rootCompactGenerator δ hδ₀) (e v) :=
        imaginaryFiniteRepresentationDifferential_intertwines_of_curves
          hV hV ρ ρ hρ hρ η δ hη hδ hη₀ hδ₀ e.toLinearMap ht v
      rw [Module.End.mem_eigenspace_iff, ← h, hv.apply_eq_smul, map_smul]
    · exact fun hz ↦ hv.2 (e.injective (hz.trans (map_zero e).symm))
  intro z hz
  rcases hu with rfl | rfl
  · exact hl z (htransfer γ hγ hγ₀ (by simpa only [one_mul] using he) z hz)
  · have hrev : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t ↦ γ (-t)) :=
      hγ.comp (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ -t) from contMDiff_id.neg)
    have hv := htransfer (fun t ↦ γ (-t)) hrev (by simpa only [neg_zero] using hγ₀)
      (by simpa only [neg_one_mul] using he) z hz
    rw [rootCompactGenerator_reverse γ hγ hγ₀, imaginaryFiniteRepresentationDifferential_neg] at hv
    simpa only [norm_neg] using hl (-z) (Module.End.hasEigenvalue_neg_iff.mp hv)

end Langlands.RealCoveringGroups
