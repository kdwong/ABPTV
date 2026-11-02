import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverFactorization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothOneParameterSubgroups

/-!
# Identification of prescribed root endpoints

The compact curve takes values in the original inverse-image subgroup of
Ma's given cover. Covering-lift uniqueness identifies it with the actual
image of the supplied rank-one curve at every real parameter. Evaluation
at pi therefore identifies the existing `rootCoverElement`; no independent
choice of a point in its covering fibre is made.

The basic comparison has the actual commuting diagram and base-curve
identity as explicit hypotheses. The differential comparison instead derives
the base-curve identity from matching actual tangent generators of smooth
one-parameter subgroups. The square corollary transports the actual source period;
neither that period nor the integrated rank-one maps are constructed here.

## Conversion glossary

The coercion from `C.preimage K` to the original total group `E` is the
existing subgroup inclusion. The prescribed endpoint remains an element
of `C.preimage M` through its actual membership proof.

The home node is `unitary_shimura.rank_one_cover_endpoint`, in
`RepresentationTheory.RealCoveringGroups`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {S U G E : Type*} [Group S] [Group U] [Group G] [Group E]
  [TopologicalSpace U] [TopologicalSpace G] [TopologicalSpace E]

/-- The actual compact curve and the actual integrated rank-one curve agree
in the original covering group, by uniqueness of covering lifts on the real line.
The equality of endpoints is derived from equality of their base curves.

Blueprint: unitary_shimura.rank_one_cover_endpoint
-/
theorem rootRotation_eq_rankOneImage
    (q : RealCoveringGroup.AlgebraicDoubleCover S U)
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsCoveringMap (C.proj : E → G))
    (K : Subgroup G) (γ : ℝ → C.preimage K)
    (hγ : Continuous γ) (hγ0 : γ 0 = 1)
    (Φ : U →* E) (hΦ : Continuous Φ) (φ : S →* G)
    (hd : C.proj.comp Φ = φ.comp q.proj)
    (η : ℝ → U) (hη : Continuous η) (hη0 : η 0 = 1)
    (hbase : ∀ t : ℝ, C.proj ((γ t) : E) = φ (q.proj (η t))) :
    (fun t : ℝ ↦ ((γ t) : E)) = fun t : ℝ ↦ Φ (η t) := by
  apply hC.eq_of_comp_eq (continuous_subtype_val.comp hγ) (hΦ.comp hη)
    (a := (0 : ℝ))
  · funext t
    change C.proj ((γ t) : E) = C.proj (Φ (η t))
    have ht := congrArg (fun f : U →* G ↦ f (η t)) hd
    exact (hbase t).trans ht.symm
  · change ((γ 0) : E) = Φ (η 0)
    rw [hγ0, hη0, map_one]
    rfl

/-- The existing prescribed root element has the literal underlying value
of the actual integrated rank-one curve at pi.

Blueprint: unitary_shimura.rank_one_cover_endpoint
-/
theorem rootCoverElement_eq_rankOneImage
    (q : RealCoveringGroup.AlgebraicDoubleCover S U)
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsCoveringMap (C.proj : E → G))
    (K M : Subgroup G) (γ : ℝ → C.preimage K)
    (hγ : Continuous γ) (hγ0 : γ 0 = 1)
    (hm : ((γ Real.pi) : E) ∈ C.preimage M)
    (Φ : U →* E) (hΦ : Continuous Φ) (φ : S →* G)
    (hd : C.proj.comp Φ = φ.comp q.proj)
    (η : ℝ → U) (hη : Continuous η) (hη0 : η 0 = 1)
    (hbase : ∀ t : ℝ, C.proj ((γ t) : E) = φ (q.proj (η t))) :
    (rootCoverElement C K M γ hm : E) = Φ (η Real.pi) :=
  congrFun (rootRotation_eq_rankOneImage q C hC K γ hγ hγ0 Φ hΦ φ hd η hη hη0 hbase)
    Real.pi

/-- The actual source-cover square identity is transported to the existing
prescribed root element. Its value is computed through the original homomorphism.

Blueprint: unitary_shimura.rank_one_cover_endpoint
-/
theorem rootCoverElement_sq_rankOneImage
    (q : RealCoveringGroup.AlgebraicDoubleCover S U)
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsCoveringMap (C.proj : E → G))
    (K M : Subgroup G) (γ : ℝ → C.preimage K)
    (hγ : Continuous γ) (hγ0 : γ 0 = 1)
    (hm : ((γ Real.pi) : E) ∈ C.preimage M)
    (Φ : U →* E) (hΦ : Continuous Φ) (φ : S →* G)
    (hd : C.proj.comp Φ = φ.comp q.proj)
    (η : ℝ → U) (hη : Continuous η) (hη0 : η 0 = 1)
    (hbase : ∀ t : ℝ, C.proj ((γ t) : E) = φ (q.proj (η t)))
    (hperiod : (η Real.pi) ^ 2 = q.z) :
    (rootCoverElement C K M γ hm : E) ^ 2 = Φ q.z := by
  rw [rootCoverElement_eq_rankOneImage q C hC K M γ hγ hγ0 hm Φ hΦ φ hd
    η hη hη0 hbase]
  exact doubleCover_image_sq q Φ (η Real.pi) hperiod

section DifferentialComparison

variable {FG HG : Type*} [NormedAddCommGroup FG] [NormedSpace ℝ FG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ FG HG}
  [ChartedSpace HG G] [LieGroup IG ∞ G] [BoundarylessManifold IG G] [T2Space G]

/-- Equality of the actual derivatives of the actual projected smooth
one-parameter subgroups implies equality of the actual lifted curves.
The global base-curve identity is derived, rather than assumed.

Blueprint: unitary_shimura.rank_one_cover_endpoint
-/
theorem rootRotation_eq_rankOneImage_of_mfderiv_eq
    (q : RealCoveringGroup.AlgebraicDoubleCover S U)
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsCoveringMap (C.proj : E → G))
    (K : Subgroup G) (γ : ℝ → C.preimage K)
    (hγ : Continuous γ) (hγ0 : γ 0 = 1)
    (Φ : U →* E) (hΦ : Continuous Φ) (φ : S →* G)
    (hd : C.proj.comp Φ = φ.comp q.proj)
    (η : ℝ → U) (hη : Continuous η) (hη0 : η 0 = 1)
    (hγs : ContMDiff 𝓘(ℝ, ℝ) IG ∞ (fun t ↦ C.proj ((γ t) : E)))
    (hηs : ContMDiff 𝓘(ℝ, ℝ) IG ∞ (fun t ↦ φ (q.proj (η t))))
    (hγm : ∀ s t : ℝ, C.proj ((γ (s + t)) : E) =
      C.proj ((γ s) : E) * C.proj ((γ t) : E))
    (hηm : ∀ s t : ℝ, φ (q.proj (η (s + t))) =
      φ (q.proj (η s)) * φ (q.proj (η t)))
    (hder : mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ C.proj ((γ t) : E)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ φ (q.proj (η t))) 0 (1 : ℝ)) :
    (fun t : ℝ ↦ ((γ t) : E)) = fun t : ℝ ↦ Φ (η t) := by
  have hγp0 : C.proj ((γ 0) : E) = 1 := by simp only [hγ0, Subgroup.coe_one, map_one]
  have hηp0 : φ (q.proj (η 0)) = 1 := by simp only [hη0, map_one]
  have heq := smooth_oneParameter_eq_of_mfderiv_eq hγs hηs hγp0 hηp0 hγm hηm hder
  exact rootRotation_eq_rankOneImage q C hC K γ hγ hγ0 Φ hΦ φ hd η hη hη0
    (fun t ↦ congrFun heq t)

end DifferentialComparison

end Langlands.RealCoveringGroups
