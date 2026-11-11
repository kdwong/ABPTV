import LanglandsLean.RepresentationTheory.RealCoveringGroups.IntegratedRootRotationPeriods
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedRankOneRotationPeriod

/-!
# The sharp square dichotomy for actual root rotations

The home node is `unitary_shimura.integrated_root_rotation_periods`, in
`RepresentationTheory.RealCoveringGroups`. The source assertions occur
after ABPTV (4.7), p. 711. The connected rank-one period theorem supplies
the nontrivial source square; it is not an assumption here. The actual
rank-one maps and their differential comparison remain explicit hypotheses.

Smooth nonfactorization is the existing `IsMetaplecticRankOneMap` on the
actual matrix SL2 carrier. Its smooth descent hypotheses are retained.
The prescribed endpoint has the original membership proof and value.
No new group, kernel element, exponential, or endpoint is introduced.
-/

noncomputable section
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {U G E FG HG : Type*} [Group U] [TopologicalSpace U]
  [IsTopologicalGroup U] [ConnectedSpace U]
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

/-- The actual square at pi is the image of the original source kernel
element, using the proved connected-cover source period.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootRotation_pi_sq_eq_kernelImage : ((γ Real.pi : E)) ^ 2 = F q.z := by
  have heq := congrFun
    (rootRotation_eq_sl2RotationLift q hq C hp K γ hγc hγ0 hγm F hF f hd hγs hfs hder)
    Real.pi
  rw [heq, ← map_pow, sl2RotationLift_pi_sq]

/-- The literal prescribed endpoint has the square obtained from the actual
connected source rotation, without an assumed source square.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootCoverElement_sq_eq_kernelImage (M : Subgroup G)
    (hm : ((γ Real.pi) : E) ∈ C.preimage M) :
    (rootCoverElement C K M γ hm : E) ^ 2 = F q.z :=
  rootRotation_pi_sq_eq_kernelImage q hq C hp K γ hγc hγ0 hγm F hF f hd hγs hfs hder

section Smooth

variable {FS HS FU HU FE HE : Type*}
  [NormedAddCommGroup FS] [NormedSpace ℝ FS] [TopologicalSpace HS]
  [NormedAddCommGroup FU] [NormedSpace ℝ FU] [TopologicalSpace HU]
  [NormedAddCommGroup FE] [NormedSpace ℝ FE] [TopologicalSpace HE]
  {IS : ModelWithCorners ℝ FS HS} {IU : ModelWithCorners ℝ FU HU}
  {IE : ModelWithCorners ℝ FE HE}
  [ChartedSpace HS (RealCoveringGroup.RealSL 2)] [ChartedSpace HU U] [ChartedSpace HE E]
  (hqD : IsLocalDiffeomorph IU IS ∞ (q.proj : U → RealCoveringGroup.RealSL 2))
  (hFs : ContMDiff IU IE ∞ F)

include hqD hFs

omit hF in
/-- Literal smooth nonfactorization is equivalent to the nontrivial square
of the original prescribed endpoint, under actual smooth descent hypotheses.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootCoverElement_sq_eq_z_iff_metaplectic (M : Subgroup G)
    (hm : ((γ Real.pi) : E) ∈ C.preimage M) :
    (rootCoverElement C K M γ hm : E) ^ 2 = C.z ↔
      IsMetaplecticRankOneMap (IS := IS) (IE := IE) q F := by
  rw [rootCoverElement_sq_eq_kernelImage q hq C hp K γ hγc hγ0 hγm F hFs.continuous f hd
    hγs hfs hder M hm]
  exact (isMetaplecticRankOneMap_iff_eq_kernel q hqD C F hFs f hd).symm

omit hF in
/-- The identity square is equivalent to absence of metaplecticity, using
the actual proved source square and actual smooth-factorization criterion.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootCoverElement_sq_eq_one_iff_not_metaplectic (M : Subgroup G)
    (hm : ((γ Real.pi) : E) ∈ C.preimage M) :
    (rootCoverElement C K M γ hm : E) ^ 2 = 1 ↔
      ¬IsMetaplecticRankOneMap (IS := IS) (IE := IE) q F := by
  rw [rootCoverElement_sq_eq_kernelImage q hq C hp K γ hγc hγ0 hγm F hFs.continuous f hd
    hγs hfs hder M hm]
  have hi := isMetaplecticRankOneMap_iff_ne_one q hqD F hFs
  constructor
  · intro h hm'
    exact (hi.mp hm') h
  · intro hm'
    by_contra h
    exact hm' (hi.mpr h)

omit hF hqD [ConnectedSpace U] [IsTopologicalGroup U] in
/-- The actual rotation of a nonmetaplectic map has a derived two-pi period.
Smooth factorization supplies an ordinary group factor; no period is assumed.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootRotation_two_pi_of_not_metaplectic
    (hm : ¬IsMetaplecticRankOneMap (IS := IS) (IE := IE) q F) :
    γ (2 * Real.pi) = 1 := by
  classical
  have hs : ∃ Ψ : RealCoveringGroup.RealSL 2 →* E,
      ContMDiff IS IE ∞ Ψ ∧ Ψ.comp q.proj = F := by
    exact not_not.mp hm
  obtain ⟨Ψ, _, hΨ⟩ := hs
  exact rootRotation_two_pi_of_factors q hq C hp K γ hγc hγ0 hγm F hFs.continuous f hd
    hγs hfs hder ⟨Ψ, hΨ⟩

end Smooth
end Langlands.RealCoveringGroups
