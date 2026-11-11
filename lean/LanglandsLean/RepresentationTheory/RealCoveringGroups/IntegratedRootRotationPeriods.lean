import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneRotationLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverEndpoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum

/-!
# Periods derived from actual rank-one maps

The home node is `unitary_shimura.integrated_root_rotation_periods`, in
`RepresentationTheory.RealCoveringGroups`. The source is ABPTV (4.6)-(4.7)
and the following discussion, p. 711, and the paragraph before Remark 4.10,
p. 712. The actual rank-one maps and their actual derivative comparison
are supplied, but neither source nor target periods are assumed.

The source rotation lift is the curve already constructed on Ma's original
SL2 cover. The full base-curve comparison is derived by one-parameter
uniqueness and the actual covering-lift theorem.

## Conversion glossary

The target compact curves take values in the existing `C.preimage K`.
Their underlying values in the original total covering group are obtained
by its existing subtype inclusion. The prescribed element remains the
literal `rootCoverElement` at pi with its original membership proof.
-/

noncomputable section
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

section Periods

variable {U G E FG HG : Type*} [Group U] [TopologicalSpace U]
  [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  [NormedAddCommGroup FG] [NormedSpace ℝ FG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ FG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
  (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2))
  (C : RealCoveringGroup.AlgebraicDoubleCover G E)
  (hp : IsCoveringMap (C.proj : E → G))
  (K : Subgroup G) (γ : ℝ → C.preimage K)
  (hγc : Continuous γ) (hγ0 : γ 0 = 1)
  (hγm : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
  (F : U →* E) (hF : Continuous F) (f : RealCoveringGroup.RealSL 2 →* G)
  (hd : C.proj.comp F = f.comp q.proj)
  (hγs : ContMDiff 𝓘(ℝ, ℝ) IG ∞ (fun t ↦ C.proj ((γ t) : E)))
  (hfs : ContMDiff 𝓘(ℝ, ℝ) IG ∞ (fun t ↦ f (sl2Rotation t)))
  (hder : mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ C.proj ((γ t) : E)) 0 (1 : ℝ) =
    mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ f (sl2Rotation t)) 0 (1 : ℝ))

include hq hp hγc hγ0 hγm hF hd hγs hfs hder

/-- The actual derivative comparison identifies the original compact curve
with the image of the constructed actual source rotation lift.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootRotation_eq_sl2RotationLift :
    (fun t : ℝ ↦ ((γ t) : E)) = fun t ↦ F (sl2RotationLift q hq t) := by
  apply rootRotation_eq_rankOneImage_of_mfderiv_eq q C hp K γ hγc hγ0 F hF f hd
    (sl2RotationLift q hq) (sl2RotationLift q hq).continuous (sl2RotationLift_zero q hq)
    hγs
  · simpa only [sl2RotationLift_proj] using hfs
  · intro s t
    simp only [hγm, Subgroup.coe_mul, map_mul]
  · intro s t
    simp only [sl2RotationLift_proj, sl2Rotation_add, map_mul]
  · have heq : (fun t : ℝ ↦ f (q.proj (sl2RotationLift q hq t))) =
        (fun t : ℝ ↦ f (sl2Rotation t)) := by
      funext t
      rw [sl2RotationLift_proj]
    change @Eq FG (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ C.proj ((γ t) : E)) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ f (q.proj (sl2RotationLift q hq t))) 0 (1 : ℝ))
    rw [heq]
    exact hder

variable [IsTopologicalGroup U]

/-- The four-pi period of the actual compact rotation is derived from the
constructed source lift, without assuming a period for either curve.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootRotation_four_pi : γ (4 * Real.pi) = 1 := by
  apply Subtype.ext
  have heq := rootRotation_eq_sl2RotationLift q hq C hp K γ hγc hγ0 hγm F hF f hd hγs hfs hder
  simpa only [sl2RotationLift_four_pi, map_one, Subgroup.coe_one] using
    congrFun heq (4 * Real.pi)

omit [IsTopologicalGroup U] in
/-- Factoring through the actual linear group gives the actual two-pi
period, using the proved period of the explicit matrix rotation.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootRotation_two_pi_of_factors
    (hfactor : ∃ Ψ : RealCoveringGroup.RealSL 2 →* E, Ψ.comp q.proj = F) :
    γ (2 * Real.pi) = 1 := by
  obtain ⟨Ψ, hΨ⟩ := hfactor
  apply Subtype.ext
  have heq := congrFun
    (rootRotation_eq_sl2RotationLift q hq C hp K γ hγc hγ0 hγm F hF f hd hγs hfs hder)
    (2 * Real.pi)
  have hf : F (sl2RotationLift q hq (2 * Real.pi)) = 1 := by
    rw [← hΨ]
    simp only [MonoidHom.comp_apply, sl2RotationLift_proj, sl2Rotation_two_pi, map_one]
  exact heq.trans hf

omit hq hp hγc hγ0 hγm hF hd hγs hfs hder [IsTopologicalGroup U] in
private theorem curve_nat_mul {D : Type*} [Group D] (η : ℝ → D) (h0 : η 0 = 1)
    (hm : ∀ s t : ℝ, η (s + t) = η s * η t) (n : ℕ) (t : ℝ) :
    η ((n : ℝ) * t) = (η t) ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, pow_zero, h0]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hm, ih, pow_succ]

/-- The fourth power of the original prescribed endpoint is the identity,
as a consequence of the constructed four-pi period.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootCoverElement_pow_four (M : Subgroup G)
    (hm : ((γ Real.pi) : E) ∈ C.preimage M) :
    rootCoverElement C K M γ hm ^ 4 = 1 := by
  have hpow : (γ Real.pi) ^ 4 = 1 := by
    rw [← curve_nat_mul γ hγ0 hγm 4 Real.pi]
    exact rootRotation_four_pi q hq C hp K γ hγc hγ0 hγm F hF f hd hγs hfs hder
  apply Subtype.ext
  exact congrArg (fun c : C.preimage K ↦ (c : E)) hpow

omit [IsTopologicalGroup U] in
/-- In the factoring case the square of the original prescribed endpoint
is the identity, without an assumed source or target period.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootCoverElement_sq_of_factors (M : Subgroup G)
    (hm : ((γ Real.pi) : E) ∈ C.preimage M)
    (hfactor : ∃ Ψ : RealCoveringGroup.RealSL 2 →* E, Ψ.comp q.proj = F) :
    rootCoverElement C K M γ hm ^ 2 = 1 := by
  have hpow : (γ Real.pi) ^ 2 = 1 := by
    rw [← curve_nat_mul γ hγ0 hγm 2 Real.pi]
    exact rootRotation_two_pi_of_factors q hq C hp K γ hγc hγ0 hγm F hF f hd
      hγs hfs hder hfactor
  apply Subtype.ext
  exact congrArg (fun c : C.preimage K ↦ (c : E)) hpow

section Spectrum

variable {FK HK V : Type*} [NormedAddCommGroup FK] [NormedSpace ℝ FK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ FK HK}
  [ChartedSpace HK (C.preimage K)]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The actual constructed period gives half-integral eigenvalues for the
existing actual imaginary representation differential.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootRotation_half_integral_eigenvalue
    (hs : ContMDiff 𝓘(ℝ, ℝ) IK ∞ γ) (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ (C.preimage K) V)
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ) (z : ℂ)
    (hz : (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := IK) γ hγ0)).HasEigenvalue z) :
    ∃ n : ℤ, z = (n : ℂ) / 2 :=
  four_pi_period_imaginary_eigenvalue hV ρ hρ γ hs hγ0 hγm
    (rootRotation_four_pi q hq C hp K γ hγc hγ0 hγm F hF f hd hγs hfs hder) z hz

omit [IsTopologicalGroup U] in
/-- An actual factorization gives integral eigenvalues for the existing
actual imaginary differential through its derived two-pi period.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootRotation_integral_eigenvalue_of_factors
    (hfactor : ∃ Ψ : RealCoveringGroup.RealSL 2 →* E, Ψ.comp q.proj = F)
    (hs : ContMDiff 𝓘(ℝ, ℝ) IK ∞ γ) (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ (C.preimage K) V)
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ) (z : ℂ)
    (hz : (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := IK) γ hγ0)).HasEigenvalue z) :
    ∃ n : ℤ, z = (n : ℂ) :=
  two_pi_period_imaginary_eigenvalue hV ρ hρ γ hs hγ0 hγm
    (rootRotation_two_pi_of_factors q hq C hp K γ hγc hγ0 hγm F hF f hd
      hγs hfs hder hfactor) z hz

end Spectrum
end Periods

end Langlands.RealCoveringGroups
