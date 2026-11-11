import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCompactPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRankOneIntegral

/-!
# The actual compact kernel between two original normalized principal series

Compose actual original restriction, the actual compact kernel, and
inverse original restriction at the target parameter. Both original
principal-series carriers and literal original function values are kept.
The actual normalized spherical vectors have the same nonzero kernel mass.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalCompactKernelCoinducedAddCommGroup
    {B G K V : Type*} [Monoid B] [Monoid G] [Monoid K]
    [AddCommGroup V] [Module ℂ V] (i : K →* G) (χ : B →* G)
    (σ : Representation ℂ B V)
    (S : Subrepresentation ((Representation.coind χ σ).comp i)) :
    AddCommGroup S.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV χ σ) S.toSubmodule


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4300000 in
/-- The actual compact kernel acts between any two original normalized
scalar principal series, with its literal compact-point formula and its
actual nonzero factor on the original normalized spherical line.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_principalSeries_compact_kernel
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
    (r : ℝ → K) (hr : Continuous r) (hadd : ∀ s t, r (s + t) = r s * r t)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (ν η : A →ₗ[ℝ] ℂ) (n : ℕ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots η
    ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
          f.val.val ((r t * u : K) : G)) ∧
      (∀ (v : P.toRepresentation.invariants) (w : Q.toRepresentation.invariants),
        v.val.val.val (1 : G) = 1 → w.val.val.val (1 : G) = 1 →
          T (v : P.toSubmodule) =
            (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) • (w : Q.toSubmodule)) ∧
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) ≠ 0 := by
  classical
  dsimp only
  let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
    (Representation.trivial ℂ M ℂ) roots ν
  let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
    (Representation.trivial ℂ M ℂ) roots η
  let C := B.comap K.subtype
  let U := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK)
    (MonoidHom.id K) C.subtype (Representation.trivial ℂ C ℂ)
  have hE := exists_original_common_compact_principalSeries_realization
    B K M hM hsq m logA hm hlog b k hBK hb hk roots
  obtain ⟨eν, heν, _⟩ := hE ν
  obtain ⟨eη, heη, _⟩ := hE η
  obtain ⟨Tn, hTn, hTnv, hmass⟩ := exists_compact_evenSineKernel_intertwiner
    𝓘(ℝ, EK) C r hr hadd hpi hconj n
  let T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation :=
    (eη.symm.toIntertwiningMap.comp Tn).comp eν.toIntertwiningMap
  have hinv (F : U.toSubmodule) (u : K) :
      (eη.symm F).val.val (u : G) = F.val.val u := by
    have h := heη (eη.symm F) u
    rw [eη.apply_symm_apply] at h
    exact h.symm
  have hpoint (f : P.toSubmodule) (u : K) :
      (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
          f.val.val ((r t * u : K) : G) := by
    change (eη.symm (Tn (eν f))).val.val (u : G) = _
    rw [hinv, hTn]
    simp only [heν]
  refine ⟨T, hpoint, ?_, hmass⟩
  intro v w hv hw
  have hvK (u : K) : v.val.val.val (u : G) = 1 := by
    have h := congrArg (fun f : P.toSubmodule ↦ f.val.val (1 : G)) (v.property u)
    change v.val.val.val ((1 : G) * (u : G)) = v.val.val.val (1 : G) at h
    simpa only [one_mul, hv] using h
  have hwK (u : K) : w.val.val.val (u : G) = 1 := by
    have h := congrArg (fun f : Q.toSubmodule ↦ f.val.val (1 : G)) (w.property u)
    change w.val.val.val ((1 : G) * (u : G)) = w.val.val.val (1 : G) at h
    simpa only [one_mul, hw] using h
  apply Subtype.ext
  apply restrictCoinduced_injective B K
    (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) roots η)
    (fun g ↦ ⟨b g, k g, hBK g⟩)
  apply Subtype.ext
  funext u
  change (T (v : P.toSubmodule)).val.val (u : G) =
    (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) * w.val.val.val (u : G)
  rw [hpoint]
  simp only [hvK, hwK, mul_one]

end Langlands.RealCoveringGroups
