import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneAbsoluteWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum

/-!
# Comparison of compact rotation weights with the original differential

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The generator and the imaginary differential are the existing actual orbit
differentials. A character of weight `k` has imaginary differential eigenvalue
`-k`; the sum of the opposite eigenspaces is independent of that sign convention.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- The actual character space is the eigenspace of the original imaginary differential.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rotationWeightSpace_eq_eigenspace
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (r : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (k : ℝ) :
    rotationWeightSpace μ r k =
      (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator (I := I) r h0)).eigenspace (-(k : ℂ)) := by
  let X := rootCompactGenerator (I := I) r h0
  ext v
  rw [mem_rotationWeightSpace, Module.End.mem_eigenspace_iff]
  constructor
  · intro hv
    let := hV
    let e := (Module.finBasis ℂ V).equivFun
    have hd := orbit_hasDerivAt_zero hV μ hμ e r hs h0 v
    have hf : (fun t : ℝ ↦ e (μ (r t) v)) =
        fun t : ℝ ↦ Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) • e v := by
      funext t
      rw [hv, map_smul]
    rw [hf] at hd
    have he := (((hasDerivAt_id (0 : ℝ)).const_mul k).ofReal_comp.mul_const Complex.I).cexp
    have he' : HasDerivAt
        (fun t : ℝ ↦ Complex.exp (((k * t : ℝ) : ℂ) * Complex.I))
        ((k : ℂ) * Complex.I) 0 := by
      simpa using he
    have hunique := hd.unique (he'.smul_const (e v))
    have hder : finiteOrbitDerivative hV μ v X = ((k : ℂ) * Complex.I) • v := by
      apply e.injective
      rw [map_smul]
      exact hunique
    rw [imaginaryFiniteRepresentationDifferential_apply, hder, smul_smul]
    rw [show Complex.I * ((k : ℂ) * Complex.I) = -(k : ℂ) by
      calc
        _ = (k : ℂ) * (Complex.I * Complex.I) := by ring
        _ = _ := by simp]
  · intro hv
    have he : Complex.I • finiteOrbitDerivative hV μ v X = -(k : ℂ) • v := hv
    have hder : finiteOrbitDerivative hV μ v X = ((k : ℂ) * Complex.I) • v := by
      calc
        finiteOrbitDerivative hV μ v X =
            (-Complex.I) • (Complex.I • finiteOrbitDerivative hV μ v X) := by
              simp [smul_smul]
        _ = ((k : ℂ) * Complex.I) • v := by
          rw [he, smul_smul]
          congr 1
          ring
    intro t
    have h := oneParameter_apply_of_eigenvector hV μ hμ r hs h0 hadd v
      ((k : ℂ) * Complex.I) hder t
    rw [show (k : ℂ) * Complex.I * (t : ℂ) =
      (((k * t : ℝ) : ℂ) * Complex.I) by push_cast; ring] at h
    exact h

/-- The absolute rotation weight is exactly the pair of differential eigenspaces in (13.13).

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem absoluteRotationWeightSpace_eq_eigenspaces
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (r : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (k : ℝ) :
    absoluteRotationWeightSpace μ r k =
      (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator (I := I) r h0)).eigenspace (k : ℂ) ⊔
      (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator (I := I) r h0)).eigenspace (-(k : ℂ)) := by
  rw [absoluteRotationWeightSpace, rotationWeightSpace_eq_eigenspace hV μ hμ r hs h0 hadd k,
    rotationWeightSpace_eq_eigenspace hV μ hμ r hs h0 hadd (-k)]
  simp only [Complex.ofReal_neg, neg_neg, sup_comm]

end Langlands.RealCoveringGroups
