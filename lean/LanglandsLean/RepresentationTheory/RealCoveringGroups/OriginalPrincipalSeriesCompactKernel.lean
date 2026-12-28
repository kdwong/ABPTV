import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CommonCompactPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRankOneIntegral

/-! # Compact convolution on the normalized spherical principal series -/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] compactCoinducedAddCommGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4300000 in
/-- Transport a compact convolution to the original principal-series
spaces by the two restriction equivalences. -/
theorem exists_original_principalSeries_compact_kernel_of_convolution
    {EG EB EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (r : ℝ → K) (w : ℝ → ℂ)
    (hw :
      let C := B.comap K.subtype
      let U := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK)
        (MonoidHom.id K) C.subtype (Representation.trivial ℂ C ℂ)
      ∃ T : Representation.IntertwiningMap U.toRepresentation U.toRepresentation,
        (∀ (f : U.toSubmodule) (u : K), (T f).val.val u =
          ∫ t in (0 : ℝ)..Real.pi, w t * f.val.val (r t * u)) ∧
        (∫ t in (0 : ℝ)..Real.pi, w t) ≠ 0)
    (ν η : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots η
    ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, w t *
          f.val.val ((r t * u : K) : G)) ∧
      (∀ (v : P.toRepresentation.invariants) (v' : Q.toRepresentation.invariants),
        v.val.val.val (1 : G) = 1 → v'.val.val.val (1 : G) = 1 →
          T (v : P.toSubmodule) =
            (∫ t in (0 : ℝ)..Real.pi, w t) • (v' : Q.toSubmodule)) ∧
      (∫ t in (0 : ℝ)..Real.pi, w t) ≠ 0 := by
  classical
  dsimp only
  let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
    (Representation.trivial ℂ M ℂ) roots ν
  let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
    (Representation.trivial ℂ M ℂ) roots η
  let C := B.comap K.subtype
  let U := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK)
    (MonoidHom.id K) C.subtype (Representation.trivial ℂ C ℂ)
  let : DiscreteTopology M := Finite.instDiscreteTopology
  have hE := exists_common_compact_principalSeries_of_discrete_cartan
    B K m logA hm hlog (Representation.trivial ℂ M ℂ) (Representation.trivial ℂ K ℂ)
    (logarithm_compact_restriction_eq_one B K M hM hsq logA) rfl b k hBK hb hk roots
  obtain ⟨eν, heν, _⟩ := hE ν
  obtain ⟨eη, heη, _⟩ := hE η
  obtain ⟨Tn, hTn, hmass⟩ := hw
  let T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation :=
    (eη.symm.toIntertwiningMap.comp Tn).comp eν.toIntertwiningMap
  have hinv (F : U.toSubmodule) (u : K) :
      (eη.symm F).val.val (u : G) = F.val.val u := by
    have h := heη (eη.symm F) u
    rw [eη.apply_symm_apply] at h
    exact h.symm
  have hpoint (f : P.toSubmodule) (u : K) :
      (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, w t *
          f.val.val ((r t * u : K) : G) := by
    change (eη.symm (Tn (eν f))).val.val (u : G) = _
    rw [hinv, hTn]
    simp only [heν]
  refine ⟨T, hpoint, ?_, hmass⟩
  intro v v' hv hv'
  have hvK (u : K) : v.val.val.val (u : G) = 1 := by
    have h := congrArg (fun f : P.toSubmodule ↦ f.val.val (1 : G)) (v.property u)
    change v.val.val.val ((1 : G) * (u : G)) = v.val.val.val (1 : G) at h
    simpa only [one_mul, hv] using h
  have hwK (u : K) : v'.val.val.val (u : G) = 1 := by
    have h := congrArg (fun f : Q.toSubmodule ↦ f.val.val (1 : G)) (v'.property u)
    change v'.val.val.val ((1 : G) * (u : G)) = v'.val.val.val (1 : G) at h
    simpa only [one_mul, hv'] using h
  apply Subtype.ext
  apply restrictCoinduced_injective B K
    (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) roots η)
    (fun g ↦ ⟨b g, k g, hBK g⟩)
  apply Subtype.ext
  funext u
  change (T (v : P.toSubmodule)).val.val (u : G) =
    (∫ t in (0 : ℝ)..Real.pi, w t) * v'.val.val.val (u : G)
  rw [hpoint]
  simp only [hvK, hwK, mul_one]

end Langlands.RealCoveringGroups
