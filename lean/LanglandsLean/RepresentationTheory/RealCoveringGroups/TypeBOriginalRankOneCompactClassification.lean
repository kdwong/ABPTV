import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRankOneGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRankOne
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalFullPairedCompactProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuinePeriodicHalfIntegralWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCharacterDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixInverseTransposeDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProductPeriods
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneAdjointRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactNormalizerImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicEndpointParity
import Mathlib.RepresentationTheory.Irreducible

/-! Rank-one compact weights and original contravariant multiplicities.

Full unverified draft. The final original algebraic application constructs
the nonlinear full turn and the actual quarter-turn Weyl comparison and
retains all four compact characters and both original inducing signs.
-/

noncomputable section

open Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Topology Classical Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option autoImplicit false

attribute [local instance] rankOneFDRepRealModule rankOneFDRepScalarTower

open LieAlgebra LieModule Matrix RealCoveringGroup
attribute [local instance] LieRing.ofAssociativeRing

section OriginalRankOneGeometry

variable {EG HG EK HK EA HA G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}

local notation "𝔤" => GroupLieAlgebra IG G
local notation "ISL" => 𝓘(ℝ, ℝ × ℝ × ℝ)

attribute [local instance] rankOneOriginalGeometryFinite rankOneOriginalGeometryRegularity

variable (C : AlgebraicDoubleCover G E)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (B : Subgroup G)

local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "p" => C.proj.comp (K̃).subtype

variable [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]
  [CompactSpace (C.preimage (cartanFixedSubgroup θ))] [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]
  [IsKilling ℝ (GroupLieAlgebra IG G)]

variable (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]

variable (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (GroupLieAlgebra IG G))

variable (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))

variable (hR : IsNormalizedRootFamily (IG := IG) («IK» := IK) («IA» := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hi a φ rot)

include hR

variable (f : a.root → RealSL 2 →* G)
  (hf : ∀ α, ContMDiff ISL IG ∞ (f α))
  (hdf : ∀ α (X : GroupLieAlgebra ISL (RealSL 2)),
    mfderiv ISL IG (f α) 1 X = φ α (sl2TangentLieEquiv X))

local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ

section OriginalCompactClassification

variable [ConnectedSpace G]
variable (eB : LieAlgebra.Orthogonal.typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
variable (hp : IsCoveringMap (C.proj : E → G))
variable (hproj : ContMDiff IK IG ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
variable (α : a.root)
variable (hperiod : (rot α (2 * Real.pi) : E) = C.z)

set_option Elab.async false in
include hf hdf in
/-- The character of the actual original compact subgroup associated with
an integral doubled weight. Its construction uses only the original
normalized root rotation and the original covering period. -/
def typeBRankOneOriginalCompactCharacter (m : ℤ) : Representation ℂ K̃ ℂ := by
  exact typeBRankOneCompactRepresentation (rot α) (hR.2.2.2.2.2 α).2.1.2.1
    (hR.2.2.2.2.2 α).2.1.2.2.1
    (typeBRankOne_original_rotation_surjective C θ hs hi B a φ rot hR eB hp hproj α)
    (fun t ht ↦ (typeBRankOne_original_rotation_kernel C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod t).mp ht) m

include hf hdf in
/-- The original character has the prescribed value at every point of the
original normalized rotation. -/
theorem typeBRankOneOriginalCompactCharacter_rotation (m : ℤ) (t : ℝ) (v : ℂ) :
    typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod m (rot α t) v = typeBRankOnePhase m t • v :=
  typeBRankOneCompactRepresentation_rotation _ _ _ _ _ m t v

include hf hdf in
/-- The actual original differential on the fixed normalized root is the
prescribed half-integral scalar. -/
theorem typeBRankOneOriginalCompactCharacter_differential
    (m : ℤ) (hρ : IsSmoothFiniteRepresentation (I := IK) inferInstance
      (typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod m)) :
    imaginaryFiniteRepresentationDifferential inferInstance
      (typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod m) hρ (compactRootVectors hR α) =
      ((m : ℂ) / 2) • 1 :=
  typeBRankOneCompactRepresentation_imaginaryDifferential _ _ _ _ _ m
    (typeBRankOne_original_rotation_localDiffeomorph C θ hs hi B a φ rot hR eB hp hproj α) hρ

include hf hdf in
/-- The half-integral character bound holds for the entire original root
family. In particular it supplies both the petite and half-level bounds. -/
theorem typeBRankOneOriginalCompactCharacter_level
    (m : ℤ) (hρ : IsSmoothFiniteRepresentation (I := IK) inferInstance
      (typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod m))
    (c : ℝ) (hc : 0 ≤ c) (hm : ‖(m : ℂ) / 2‖ ≤ c) :
    HasRepresentationLevelAtMost inferInstance
      (typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod m) hρ (compactRootVectors hR) c := by
  let ρ := typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m
  have hD := typeBRankOneOriginalCompactCharacter_differential C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m hρ
  refine ⟨hc, ?_⟩
  intro β z hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have H := hv.apply_eq_smul
  rcases typeBRankOne_original_rootVector_sign C θ hs hi B a φ rot hR eB hproj α β with HZ | HZ
  · rw [HZ, hD] at H
    have he : (m : ℂ) / 2 = z := mul_right_cancel₀ hv.2 H
    rwa [← he]
  · rw [HZ, imaginaryFiniteRepresentationDifferential_neg, hD] at H
    have he : -((m : ℂ) / 2) = z := mul_right_cancel₀ hv.2 (by simpa using H)
    simpa only [← he, norm_neg] using hm

include hf hdf in
set_option backward.isDefEq.respectTransparency false in
/-- Every listed character is a genuine irreducible petite type for all
the actual original normalized roots, as required by Definition 4.9. -/
theorem typeBRankOneOriginalCompactCharacter_properties
    (m : ℤ) (hm : IsTypeBRankOnePetiteDoubledWeight m) :
    let ρ := typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod m
    Representation.IsIrreducible ρ ∧ (preimageCover C K₀).IsGenuine ρ ∧
      ∃ hρ : IsSmoothFiniteRepresentation (I := IK) inferInstance ρ,
        HasRepresentationLevelAtMost inferInstance ρ hρ (compactRootVectors hR) 2 := by
  intro ρ
  let γ := rot α
  let h₀ := (hR.2.2.2.2.2 α).2.1.2.1
  let hadd := (hR.2.2.2.2.2 α).2.1.2.2.1
  let hsurj := typeBRankOne_original_rotation_surjective C θ hs hi B a φ rot hR eB hp hproj α
  let hker := fun t ht ↦ (typeBRankOne_original_rotation_kernel C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod t).mp ht
  let hloc := typeBRankOne_original_rotation_localDiffeomorph C θ hs hi B a φ rot hR eB hp hproj α
  obtain ⟨hiρ, hgρ, hρ, hbound⟩ :=
    typeBRankOneCompactRepresentation_petite γ h₀ hadd hsurj hker m hm hloc
  have hz : rot α (2 * Real.pi) = (preimageCover C K₀).z := Subtype.ext hperiod
  refine ⟨hiρ, ?_, hρ, ⟨by norm_num, ?_⟩⟩
  · intro v
    have H := LinearMap.congr_fun hgρ v
    change ρ (rot α (2 * Real.pi)) v = -v at H
    rwa [hz] at H
  · intro β z hzβ
    rcases typeBRankOne_original_rootVector_sign C θ hs hi B a φ rot hR eB hproj α β with H | H
    · rw [H] at hzβ
      exact hbound z hzβ
    · rw [H, imaginaryFiniteRepresentationDifferential_neg] at hzβ
      obtain ⟨v, hv⟩ := hzβ.exists_hasEigenvector
      have heig : (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
          (compactRootVectors hR α)).HasEigenvalue (-z) := by
        apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
        refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv.2⟩
        have H := hv.apply_eq_smul
        change -(imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
          (compactRootVectors hR α) v) = z • v at H
        simpa only [neg_smul, neg_neg] using congrArg Neg.neg H
      simpa only [norm_neg] using hbound (-z) heig

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

include hf hdf in
/-- Exhaustion and uniqueness for irreducible genuine petite types on the
literal original compact subgroup, retaining the complete original
normalized root family in the hypotheses. -/
theorem existsUnique_typeBRankOneOriginalCompactCharacter
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K̃ V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ)
    (hgρ : (preimageCover C K₀).IsGenuine ρ)
    (hlevel : HasRepresentationLevelAtMost hV ρ hρ (compactRootVectors hR) 2) :
    ∃! m : ℤ, IsTypeBRankOnePetiteDoubledWeight m ∧
      Nonempty (Representation.Equiv ρ
        (typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
          f hf hdf eB hp hproj α hperiod m)) := by
  have hrot := (hR.2.2.2.2.2 α).2.1
  have hz : rot α (2 * Real.pi) = (preimageCover C K₀).z := Subtype.ext hperiod
  have hg : ρ (rot α (2 * Real.pi)) = -1 := by
    rw [hz]
    exact LinearMap.ext hgρ
  have hper := hrot.four_pi_of_integrates C hp K₀ hproj (f α) (hf α) (hdf α)
  exact existsUnique_typeBRankOneCompactRepresentation (rot α) hrot.2.1 hrot.2.2.1
    (typeBRankOne_original_rotation_surjective C θ hs hi B a φ rot hR eB hp hproj α)
    (fun t ht ↦ (typeBRankOne_original_rotation_kernel C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod t).mp ht)
    (typeBRankOne_original_rotation_localDiffeomorph C θ hs hi B a φ rot hR eB hp hproj α)
    hper hV ρ hρ hg (hlevel.2 α)

local instance rankOneInducingRealModule (δ : FDRep ℂ M̃) : Module ℝ δ :=
  Module.restrictScalars ℝ ℂ δ
local instance rankOneInducingScalarTower (δ : FDRep ℂ M̃) : IsScalarTower ℝ ℂ δ :=
  IsScalarTower.restrictScalars ℝ ℂ δ

include hf hdf eB hp hproj α hperiod in
set_option backward.isDefEq.respectTransparency false in
/-- Every actual original genuine irreducible inducing representation has
one of the two half-level compact extensions, with its inducing label
identified on the original half-turn generator. -/
theorem exists_typeBRankOneOriginalInducingCharacter
    (hAcomm : ∀ x y : A₀, Commute (x : G) (y : G))
    (δ : FDRep ℂ M̃) [Representation.IsIrreducible δ.ρ]
    (hgδ : (preimageCover C M₀).IsGenuine δ.ρ) :
    ∃ (m₀ : ℤ) (eδ : δ ≃ₗ[ℂ] ℂ) (μ₀ : Representation ℂ K̃ δ)
      (hμ₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀),
      (m₀ = -1 ∨ m₀ = 1) ∧ μ₀.comp (coveredCartanInclusion hR) = δ.ρ ∧
        Representation.IsIrreducible μ₀ ∧ (preimageCover C K₀).IsGenuine μ₀ ∧
        HasRepresentationLevelAtMost inferInstance μ₀ hμ₀ (compactRootVectors hR) (1 / 2) ∧
        ∀ t v, μ₀ (rot α t) v = typeBRankOnePhase m₀ t • v := by
  let g := prescribedRootElements hR α
  obtain ⟨hcyclic, hgen⟩ := typeBRankOne_original_cartan_cyclic C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj hAcomm α
  letI : IsMulCommutative M̃ := IsMulCommutative.of_comm fun m n ↦ by
    obtain ⟨k, hk⟩ := hcyclic m
    obtain ⟨l, hl⟩ := hcyclic n
    rw [← hk, ← hl, ← _root_.zpow_add, ← _root_.zpow_add, add_comm]
  have hdim : Module.finrank ℂ δ = 1 := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative δ.ρ
  obtain ⟨Eδ : ℂ ≃ₗ[ℂ] δ⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hdim
  let eδ := Eδ.symm
  obtain ⟨c, hc⟩ := typeBRankOne_endomorphism_scalar eδ (δ.ρ g)
  have hg2 : g^2 = (preimageCover C M₀).z := by
    apply Subtype.ext
    change (rot α Real.pi : E)^2 = C.z
    have H := congrArg (fun x : K̃ ↦ (x : E))
      ((hR.2.2.2.2.2 α).2.1.2.2.1 Real.pi Real.pi)
    rw [← two_mul] at H
    have Hsq : (rot α Real.pi : E)^2 = (rot α (2 * Real.pi) : E) := by
      simpa only [pow_two, Subgroup.coe_mul] using H.symm
    exact Hsq.trans hperiod
  have hsq : δ.ρ g * δ.ρ g = -1 := by
    rw [← map_mul, ← pow_two, hg2]
    exact LinearMap.ext hgδ
  rw [hc] at hsq
  have hc2 : c^2 = -1 := by
    have H := congrArg (fun T : Module.End ℂ δ ↦ eδ (T (eδ.symm 1))) hsq
    simpa [Module.End.mul_apply, smul_smul, pow_two] using H
  have hfactor : (c - Complex.I) * (c + Complex.I) = 0 := by
    calc
      _ = c^2 - Complex.I^2 := by ring
      _ = 0 := by rw [hc2]; norm_num
  obtain ⟨m₀, hm₀, hphase⟩ : ∃ m₀ : ℤ,
      (m₀ = -1 ∨ m₀ = 1) ∧ typeBRankOnePhase m₀ Real.pi = c := by
    rcases mul_eq_zero.mp hfactor with H | H
    · refine ⟨-1, Or.inl rfl, ?_⟩
      rw [typeBRankOnePhase_minus_one_pi, sub_eq_zero.mp H]
    · refine ⟨1, Or.inr rfl, ?_⟩
      rw [typeBRankOnePhase_one_pi, eq_neg_of_add_eq_zero_left H]
  let χ := typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m₀
  let μ₀ : Representation ℂ K̃ δ := eδ.symm.conjRingEquiv.toMonoidHom.comp χ
  let T : Representation.Equiv μ₀ χ := Representation.Equiv.mk eδ (fun k ↦ by
    ext v
    change eδ (eδ.symm (χ k (eδ v))) = χ k (eδ v)
    rw [eδ.apply_symm_apply])
  have hcartan : ∀ m v, eδ (δ.ρ m v) = χ (coveredCartanInclusion hR m) (eδ v) := by
    apply typeBRankOne_intertwines_of_generator g hgen δ.ρ
      (χ.comp (coveredCartanInclusion hR)) eδ.toLinearMap
    intro v
    rw [hc]
    change eδ (c • v) = _
    rw [eδ.map_smul]
    change c • eδ v = χ (rot α Real.pi) (eδ v)
    rw [typeBRankOneOriginalCompactCharacter_rotation, hphase]
  have hres : μ₀.comp (coveredCartanInclusion hR) = δ.ρ := by
    ext m v
    apply eδ.injective
    exact (IntertwiningMap.isIntertwining μ₀ χ T.toIntertwiningMap
      (coveredCartanInclusion hR m) v).trans (hcartan m v).symm
  have hmset : IsTypeBRankOnePetiteDoubledWeight m₀ := by
    rcases hm₀ with rfl | rfl <;> simp [IsTypeBRankOnePetiteDoubledWeight]
  obtain ⟨_, _, hsχ, _⟩ := typeBRankOneOriginalCompactCharacter_properties C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m₀ hmset
  have hbound : ‖(m₀ : ℂ) / 2‖ ≤ (1 : ℝ) / 2 := by
    rcases hm₀ with rfl | rfl <;> norm_num [norm_div, Complex.norm_intCast]
  have hhalfχ := typeBRankOneOriginalCompactCharacter_level C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m₀ hsχ (1 / 2) (by norm_num) hbound
  let hsμ := isSmoothFiniteRepresentation_of_representationEquiv hsχ T.symm
  letI : Representation.IsIrreducible (μ₀.comp (coveredCartanInclusion hR)) := hres.symm ▸ inferInstance
  have hiμ : Representation.IsIrreducible μ₀ :=
    by
      letI : Representation.IsIrreducible χ := typeBRankOneCompactRepresentation_irreducible _ _ _ _ _ m₀
      exact irreducible_of_representationEquiv T
  have hgμ : (preimageCover C K₀).IsGenuine μ₀ := by
    intro v
    have H := LinearMap.congr_fun (DFunLike.congr_fun hres (preimageCover C M₀).z) v
    exact H.trans (hgδ v)
  have hhalfμ := (hasRepresentationLevelAtMost_iff_of_equiv inferInstance inferInstance
    μ₀ χ hsμ hsχ T (compactRootVectors hR) (1 / 2)).mpr hhalfχ
  refine ⟨m₀, eδ, μ₀, hsμ, hm₀, hres, hiμ, hgμ, hhalfμ, ?_⟩
  intro t v
  apply eδ.injective
  calc
    eδ (μ₀ (rot α t) v) = χ (rot α t) (eδ v) :=
      IntertwiningMap.isIntertwining μ₀ χ T.toIntertwiningMap (rot α t) v
    _ = typeBRankOnePhase m₀ t • eδ v :=
      typeBRankOneOriginalCompactCharacter_rotation C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod m₀ t (eδ v)
    _ = eδ (typeBRankOnePhase m₀ t • v) := (eδ.map_smul _ v).symm

include hf hdf in
/-- Both half-level signs give actual original genuine pseudospherical
inducing characters. -/
theorem typeBRankOneOriginalHalfCharacter_inducing
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (m₀ : ℤ) (hm₀ : m₀ = -1 ∨ m₀ = 1) :
    let μ₀ := typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod m₀
    IsPseudosphericalMType hR (μ₀.comp (coveredCartanInclusion hR)) ∧
      (preimageCover C M₀).IsGenuine (μ₀.comp (coveredCartanInclusion hR)) := by
  intro μ₀
  have hmset : IsTypeBRankOnePetiteDoubledWeight m₀ := by
    rcases hm₀ with rfl | rfl <;> simp [IsTypeBRankOnePetiteDoubledWeight]
  obtain ⟨hiμ, hgμ, hsμ, _⟩ := typeBRankOneOriginalCompactCharacter_properties C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m₀ hmset
  letI : Representation.IsIrreducible μ₀ := hiμ
  have hbound : ‖(m₀ : ℂ) / 2‖ ≤ (1 : ℝ) / 2 := by
    rcases hm₀ with rfl | rfl <;> norm_num [norm_div, Complex.norm_intCast]
  have hhalf := typeBRankOneOriginalCompactCharacter_level C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m₀ hsμ (1 / 2) (by norm_num) hbound
  letI : LieAlgebra.HasCentralRadical ℝ 𝔤 :=
    LieAlgebra.hasCentralRadical_of_radical_le ℝ _ (by rw [LieAlgebra.radical_eq_bot]; exact bot_le)
  have hfour (β : a.root) : rot β (4 * Real.pi) = 1 :=
    ((hR.2.2.2.2.2 β).2.1).four_pi_of_integrates C hp K₀ hproj (f β) (hf β) (hdf β)
  refine ⟨isPseudosphericalMType_comp_coveredCartanInclusion hR hp hproj ha inferInstance
    hfour μ₀ hsμ hhalf, ?_⟩
  intro v
  exact hgμ v

include hf hdf eB hp hproj hperiod in
set_option backward.isDefEq.respectTransparency false in
/-- The complete original rank-one table, after the original nonlinear
period and actual root-reflection comparison have been constructed.
Every multiplicity is the literal contravariant original Cartan Hom,
with the full quotient action of Definition 10.5. -/
theorem typeBRankOne_originalTable_of_quarterComparison
    (hAcomm : ∀ x y : A₀, Commute (x : G) (y : G))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (q : a.root → Ñ) (hq : ∀ β, (q β : E) = (rot β (Real.pi / 2) : E))
    (w : (Ñ ⧸ D̃) ≃* (IsKilling.rootSystem a).weylGroup)
    (hw : ∀ β, w (QuotientGroup.mk (q β)) =
      RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β) :
    ∃ (sgn : (Ñ ⧸ D̃) →* ℂˣ) (χ : ℤ → Representation ℂ K̃ ℂ),
      (sgn (QuotientGroup.mk (q α)) : ℂ) = -1 ∧
      (∀ m t v, χ m (rot α t) v = typeBRankOnePhase m t • v) ∧
      (∀ m, IsTypeBRankOnePetiteDoubledWeight m →
        Representation.IsIrreducible (χ m) ∧ (preimageCover C K₀).IsGenuine (χ m) ∧
        ∃ hχ : IsSmoothFiniteRepresentation (I := IK) inferInstance (χ m),
          HasRepresentationLevelAtMost inferInstance (χ m) hχ (compactRootVectors hR) 2) ∧
      (∀ m₀ : ℤ, (m₀ = -1 ∨ m₀ = 1) →
        IsPseudosphericalMType hR ((χ m₀).comp (coveredCartanInclusion hR)) ∧
          (preimageCover C M₀).IsGenuine ((χ m₀).comp (coveredCartanInclusion hR))) ∧
      (∀ (τ : FDRep ℂ K̃) (hiτ : Representation.IsIrreducible τ.ρ)
        (hsτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
        (hgτ : (preimageCover C K₀).IsGenuine τ.ρ),
        HasRepresentationLevelAtMost inferInstance τ.ρ hsτ (compactRootVectors hR) 2 →
        ∃! m : ℤ, IsTypeBRankOnePetiteDoubledWeight m ∧ Nonempty (Representation.Equiv τ.ρ (χ m))) ∧
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (m₀ : ℤ) (eδ : δ ≃ₗ[ℂ] ℂ) (μ₀ : Representation ℂ K̃ δ)
          (hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
          (hδ : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
          (m₀ = -1 ∨ m₀ = 1) ∧ Representation.IsIrreducible μ₀ ∧ (preimageCover C K₀).IsGenuine μ₀ ∧
          HasRepresentationLevelAtMost inferInstance μ₀ hsμ (compactRootVectors hR) (1 / 2) ∧
          ∀ m, IsTypeBRankOnePetiteDoubledWeight m →
            ((∃ T : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ (χ m), T ≠ 0) ↔
              ∃ k : ℤ, m - m₀ = 4 * k) ∧
            Module.finrank ℂ (CompactMultiplicity (C.preimage A₀) K̃ δ.ρ (χ m)) =
              (if ∃ k : ℤ, m - m₀ = 4 * k then 1 else 0) ∧
            ((∃ k : ℤ, m - m₀ = 4 * k) →
              Nonempty (Representation.Equiv
                (compactMultiplicityRepresentation («μ» := χ m) hδ)
                (scalarCharacterTwist (if m = m₀ then 1 else sgn)
                  (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)))) := by
  classical
  obtain ⟨hQ2, hQne, hQgen⟩ := typeBRankOne_originalWeyl_quarter_data C θ hs hi B a φ rot hR
    f hf hdf eB hproj hAcomm α q hq w hw
  let sgn := typeBRankOneWeylSign (QuotientGroup.mk (q α)) hQ2 hQne hQgen
  let χ := typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod
  have hsgn : (sgn (QuotientGroup.mk (q α)) : ℂ) = -1 :=
    typeBRankOneWeylSign_quarter _ hQ2 hQne hQgen
  have hχ (m : ℤ) (t : ℝ) (v : ℂ) : χ m (rot α t) v = typeBRankOnePhase m t • v :=
    typeBRankOneOriginalCompactCharacter_rotation C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod m t v
  refine ⟨sgn, χ, hsgn, hχ, ?_, ?_, ?_, ?_⟩
  · intro m hm
    exact typeBRankOneOriginalCompactCharacter_properties C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod m hm
  · intro m₀ hm₀
    exact typeBRankOneOriginalHalfCharacter_inducing C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod ha m₀ hm₀
  · intro τ hiτ hsτ hgτ hτ
    letI : Representation.IsIrreducible τ.ρ := hiτ
    exact existsUnique_typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod inferInstance τ.ρ hsτ hgτ hτ
  · intro δ hps hgδ
    letI : Representation.IsIrreducible δ.ρ := hps.1
    obtain ⟨m₀, eδ, μ₀, hsμ, hm₀, hδ, hiμ, hgμ, hhalfμ, hμ⟩ :=
      exists_typeBRankOneOriginalInducingCharacter C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod hAcomm δ hgδ
    obtain ⟨_, hgen⟩ := typeBRankOne_original_cartan_cyclic C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj hAcomm α
    have hqin : Subgroup.inclusion (inf_le_left : Ñ ≤ K̃) (q α) = rot α (Real.pi / 2) :=
      Subtype.ext (hq α)
    have hqinv : Subgroup.inclusion (inf_le_left : Ñ ≤ K̃) (q α)⁻¹ = rot α (-Real.pi / 2) := by
      have H : rot α (-Real.pi / 2) = (rot α (Real.pi / 2))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← (hR.2.2.2.2.2 α).2.1.2.2.1, neg_div, neg_add_cancel,
          (hR.2.2.2.2.2 α).2.1.2.1]
      rw [map_inv, hqin, H]
    refine ⟨m₀, eδ, μ₀, hsμ, hδ, hm₀, hiμ, hgμ, hhalfμ, ?_⟩
    intro m hm
    refine ⟨?_, ?_, ?_⟩
    · exact typeBRankOne_original_occurrence_iff (C.preimage A₀) K̃ δ.ρ (χ m) μ₀ hδ
        (rot α) m m₀ (hχ m) hμ (prescribedRootElements hR α) rfl hgen
        (LinearEquiv.refl ℂ ℂ) eδ
    · exact typeBRankOne_original_multiplicity_finrank (C.preimage A₀) K̃ δ.ρ (χ m) μ₀ hδ
        (rot α) m m₀ (hχ m) hμ (prescribedRootElements hR α) rfl hgen
        (LinearEquiv.refl ℂ ℂ) eδ
    · intro hc
      exact ⟨typeBRankOne_originalWeylMultiplicityEquiv (C.preimage A₀) K̃ δ.ρ (χ m) μ₀ hδ
        (rot α) m m₀ (hχ m) hμ (prescribedRootElements hR α) rfl hgen
        (LinearEquiv.refl ℂ ℂ) eδ (q α) hqin hqinv hQgen sgn hsgn hm hm₀ hc⟩

end OriginalCompactClassification

end OriginalRankOneGeometry

end Langlands.RealCoveringGroups
