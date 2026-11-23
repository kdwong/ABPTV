import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalStandardRankOneFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalMultiplicityIntegral

/-! # Original simple intertwiners under the constructed evaluation maps -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {F H G A M U : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (IG : ModelWithCorners ℝ F H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup IG ∞ G]
  [AddCommGroup A] [Module ℝ A] [Group M]
  [AddCommGroup U] [Module ℂ U]
  (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
  (roots : Finset (A →ₗ[ℝ] ℝ)) (rho : Representation ℂ K U)

local notation "delta" => Representation.trivial ℂ M ℂ
local notation "PS(" nu ")" => normalizedPrincipalSeries IG B K m logA delta roots nu
local notation "CM" => CompactMultiplicity B K (Representation.trivial ℂ ↥(B ⊓ K) ℂ) rho

local instance simpleIntegralPrincipalAdd (nu : A →ₗ[ℝ] ℂ) :
    AddCommGroup PS(nu).toSubmodule := Submodule.addCommGroup (R := ℂ) _

/-- The standard operator on spherical multiplicities in Frobenius coordinates. -/
def sphericalFrobeniusOperator
    (E : ∀ ν : A →ₗ[ℝ] ℂ, rho.IntertwiningMap PS(ν).toRepresentation ≃ₗ[ℂ] CM)
    (ξ η : A →ₗ[ℝ] ℂ) (L : PS(ξ).toRepresentation.IntertwiningMap PS(η).toRepresentation) :
    Module.End ℂ CM :=
  (E η).toLinearMap.comp ((IntertwiningMap.llcomp rho PS(ξ).toRepresentation
    PS(η).toRepresentation L).comp (E ξ).symm.toLinearMap)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Frobenius restriction of the actual original simple intertwiner has
the normalized compact integral, by evaluation of its original kernel. -/
theorem original_simple_integral_family_of_frobenius
    (E : ∀ nu : A →ₗ[ℝ] ℂ, rho.IntertwiningMap PS(nu).toRepresentation ≃ₗ[ℂ] CM)
    (he : ∀ (nu : A →ₗ[ℝ] ℂ)
      (f : rho.IntertwiningMap PS(nu).toRepresentation) (v : U),
      E nu f v = (f v).val.val (1 : G))
    (source target : ℂ → A →ₗ[ℝ] ℂ)
    (L : ∀ z : ℂ, PS(source z).toRepresentation.IntertwiningMap
      PS(target z).toRepresentation) (r : ℝ → K) :
    let e := compactMultiplicitySubgroupOfEquiv B K rho
    let simple := fun z : ℂ ↦ e.conj (sphericalFrobeniusOperator IG B K m logA roots rho E (source z) (target z) (L z))
    (∀ f v, MeromorphicOn (fun z : ℂ ↦ simple z f v) Set.univ) →
    (∀ (s : ℝ), 0 < s → ∀ (f : PS(source (s : ℂ)).toSubmodule) (u : K),
      (L (s : ℂ) f).val.val (u : G) =
        (centeredSineKernelMoment s 0)⁻¹ •
          (Representation.trivial ℂ K ℂ) (r (-(Real.pi / 2)))
            (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
              f.val.val ((r t * u : K) : G))) →
    IsNormalizedRankOneMultiplicityFamily (B.subgroupOf K) r rho
      (Representation.trivial ℂ K ℂ) 0 simple := by
  intro e simple hmer hkernel
  apply isNormalizedRankOneMultiplicityFamily_of_original_integrals
    IG B K m logA delta roots (fun s ↦ source (s : ℂ)) (fun s ↦ target (s : ℂ))
    rho (Representation.trivial ℂ K ℂ) r 0 (fun s _ ↦ L (s : ℂ))
    (fun s hs ↦ hkernel s hs) simple hmer
  intro s hs f
  let F := (E (source (s : ℂ))).symm (e.symm f)
  refine ⟨F, ?_, ?_⟩
  · intro v
    have hv := he (source (s : ℂ)) F v
    have hF : E (source (s : ℂ)) F = e.symm f := (E _).apply_symm_apply _
    rw [hF] at hv
    exact hv
  · intro v
    change E (target (s : ℂ)) ((L (s : ℂ)).comp F) v = _
    exact he (target (s : ℂ)) ((L (s : ℂ)).comp F) v

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.original_simple_integral_family_of_frobenius
