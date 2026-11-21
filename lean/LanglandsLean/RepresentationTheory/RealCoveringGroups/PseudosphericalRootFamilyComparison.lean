import LanglandsLean.RepresentationTheory.RealCoveringGroups.SubgroupLieAlgebraUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups

/-! # Independence of the normalized family for pseudospherical Cartan types -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance pseudosphericalRootFamilyComparisonRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance pseudosphericalRootFamilyComparisonFiniteLie
    {EG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G) :=
  inferInstanceAs (FiniteDimensional ℝ EG)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Two normalized root families for the same Borel and Cartan involution
define the same pseudospherical representations of the covered Cartan.

Blueprint: unitary_shimura.normalized_root_rotation_sign
-/
theorem isPseudosphericalMType_iff_of_normalizedRootFamilies
    {G E EG EA₁ EA₂ EK₁ EK₂ V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [Group E] [TopologicalSpace E] [T2Space E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (B : Subgroup G)
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [NormedAddCommGroup EA₁] [NormedSpace ℝ EA₁] [CompleteSpace EA₁]
    [FiniteDimensional ℝ EA₁] [ChartedSpace EA₁ (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, EA₁) ∞ (borelThetaIntersection θ B)]
    [NormedAddCommGroup EA₂] [NormedSpace ℝ EA₂] [CompleteSpace EA₂]
    [FiniteDimensional ℝ EA₂] [ChartedSpace EA₂ (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, EA₂) ∞ (borelThetaIntersection θ B)]
    [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁] [CompleteSpace EK₁]
    [FiniteDimensional ℝ EK₁] [ChartedSpace EK₁ (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, EK₁) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂] [CompleteSpace EK₂]
    [FiniteDimensional ℝ EK₂] [ChartedSpace EK₂ (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, EK₂) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    {a₁ a₂ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)}
    [a₁.IsCartanSubalgebra] [a₂.IsCartanSubalgebra]
    (hneg : ∀ x : a₁, mulAutDifferential θ hs hsi (x : GroupLieAlgebra 𝓘(ℝ, EG) G) = -x)
    {φ₁ : a₁.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G}
    {φ₂ : a₂.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G}
    {γ₁ : a₁.root → ℝ → C.preimage (cartanFixedSubgroup θ)}
    {γ₂ : a₂.root → ℝ → C.preimage (cartanFixedSubgroup θ)}
    (h₁ : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK₁)) (IA := 𝓘(ℝ, EA₁))
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a₁ φ₁ γ₁)
    (h₂ : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK₂)) (IA := 𝓘(ℝ, EA₂))
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a₂ φ₂ γ₂)
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (C.preimage (compactCartanIntersection θ B)) V) :
    IsPseudosphericalMType h₁ ρ ↔ IsPseudosphericalMType h₂ ρ := by
  have ha : a₁ = a₂ := IsSubgroupLieAlgebra.eq_of_same_subgroup h₁.2.2.2.1 h₂.2.2.2.1
  subst a₂
  let := h₁.2.2.2.2.1
  let K := C.preimage (cartanFixedSubgroup θ)
  let i := C.proj.comp K.subtype
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hid : ContMDiff 𝓘(ℝ, EK₂) 𝓘(ℝ, EK₁) ∞ (MonoidHom.id K : K → K) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (MonoidHom.id K) continuous_id
  have hend (α : a₁.root) : prescribedRootElements h₂ α = prescribedRootElements h₁ α ∨
      prescribedRootElements h₂ α = (prescribedRootElements h₁ α)⁻¹ := by
    let p₁ := (h₁.2.2.2.2.2 α).1
    let p₂ := (h₂.2.2.2.2.2 α).1
    let r₁ := (h₁.2.2.2.2.2 α).2.1
    let r₂ := (h₂.2.2.2.2.2 α).2.1
    have hr₂ : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK₁)) i
        (φ₂ α) (γ₂ α) := ⟨hid.comp r₂.1, r₂.2⟩
    have hgen := cartan_root_generator_eq_or_eq_neg a₁ (mulAutDifferential θ hs hsi) hneg α
      (φ₁ α) (φ₂ α) p₁.2.1 p₂.2.1 p₁.2.2.2.1 p₂.2.2.2.1 p₁.2.2.2.2.2 p₂.2.2.2.2.2
    exact rootCoverElement_eq_or_inv_of_eq_or_reverse C (cartanFixedSubgroup θ)
      (compactCartanIntersection θ B) (γ₁ α) (γ₂ α) r₁.map_neg
      (h₁.2.2.2.2.2 α).2.2 (h₂.2.2.2.2.2 α).2.2
      (r₁.eq_or_reverse_of_generator_eq_or_eq_neg hr₂ p₁.1 hgen)
  have he (α : a₁.root) :
      Module.End.HasEigenvalue (ρ (prescribedRootElements h₂ α)) (-1) ↔
        Module.End.HasEigenvalue (ρ (prescribedRootElements h₁ α)) (-1) := by
    rcases hend α with h | h
    · rw [h]
    · rw [h, hasEigenvalue_inv_neg_one_iff]
  exact ⟨fun h ↦ ⟨h.1, fun α he₂ ↦ h.2 α ((he α).mp he₂)⟩,
    fun h ↦ ⟨h.1, fun α he₁ ↦ h.2 α ((he α).mpr he₁)⟩⟩

end Langlands.RealCoveringGroups
