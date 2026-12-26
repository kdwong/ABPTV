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

omit hq hp hγc hγ0 hγm hF hd hγs hfs hder [IsTopologicalGroup U] in
theorem oneParameterGroup_nat_mul {D : Type*} [Group D] (η : ℝ → D) (h0 : η 0 = 1)
    (hm : ∀ s t : ℝ, η (s + t) = η s * η t) (n : ℕ) (t : ℝ) :
    η ((n : ℝ) * t) = (η t) ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, pow_zero, h0]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hm, ih, pow_succ]

end Periods
end Langlands.RealCoveringGroups
