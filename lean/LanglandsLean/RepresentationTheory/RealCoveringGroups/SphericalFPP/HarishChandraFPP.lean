import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Section13SphericalIntertwiners
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.DerivedAdjointCartanFactors

/-! # Spherical FPP for a split real group in its inducing coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Module
open Representation RootPairing TauCeti Matrix Filter
open scoped ComplexOrder Classical Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped OriginalSplitReal

set_option quotPrecheck false
set_option autoImplicit false
attribute [local irreducible] AlgebraicGeometry.instCartesianMonoidalCategoryOverScheme
attribute [local irreducible] HasFiniteCartanReflectionFactors sphericalFrobeniusOperator
  HasSphericalReducedFactorization HasSphericalOrdinaryValues IsHermitianSphericalLongForm

variable (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] (T B : Subobject G)
  [IsAffine (T : Grp (Over S)).X.left] [Smooth (T : Grp (Over S)).X.hom]
  (θ : MulAut (pt ⟶ G.X)) (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
  (Y : a) (cA : a ≃ₗ[ℝ] Model (T : Grp (Over S)))
  (m : subgroupSchemePoints G B pt →*
    ↥(subgroupSchemePoints G B pt ⊓ cartanFixedSubgroup θ))
  (logA : subgroupSchemePoints G B pt →* Multiplicative (Model (T : Grp (Over S))))
  (h : IsOriginalGeometricBorelFactorization G T B θ a Y cA m logA)
  (hreg : ∀ α : a.root, α.1 Y ≠ 0)

local notation "Q" => subgroupSchemePoints G B pt
local notation "K" => cartanFixedSubgroup θ
local notation "rho₀" => complexifiedDerivedAdjoint (I := Chart G) (cartanFixedSubgroup θ).subtype
local notation "delta₀" => Representation.trivial ℂ ↥(Q ⊓ K) ℂ
local notation "D" => derivedSeries ℝ (Tangent G) 1
local notation "aD" => a.comap (D).incl

/-- The simple coroots of the prescribed positive system in the inducing coordinates. -/
def originalSphericalSimpleCoroots : Finset (Model (T : Grp (Over S))) := by
  let : HasCentralRadical ℝ (Tangent G) :=
    original_geometric_borel_hasCentralRadical G T B θ a Y cA m logA h
  let : IsTriangularizable ℝ a (Tangent G) :=
    original_geometric_borel_isTriangularizable G T B θ a Y cA m logA h
  let : (aD).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  let : IsTriangularizable ℝ aD D :=
    Langlands.RootData.isTriangularizable_comap_ideal a D
  let : IsKilling ℝ D := isKilling_derivedSeries
  let parameters := exists_derivedCartan_positive_parameter a Y hreg cA
  let base := parameters.choose_spec.choose
  let coordinate := parameters.choose_spec.choose_spec.choose
  exact base.support.image (coordinate ∘ (IsKilling.rootSystem aD).coroot)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 8000000 in
/-- The spherical fundamental-parallelepiped theorem for the normalized
principal series of the prescribed split real group.

Blueprint: unitary_shimura.spherical_fpp
-/
theorem sphericalFPP :
    SphericalFPP (F := Model G) Q K m logA (OriginalSpherical.positiveRoots G T a Y cA)
      (originalSphericalSimpleCoroots G T B θ a Y cA m logA h hreg) := by
  classical
  let : FiniteDimensional ℝ (Tangent G) := originalCompactComponentsFinite G
  let : FiniteDimensional ℝ D :=
    FiniteDimensional.of_injective (D).incl.toLinearMap Subtype.val_injective
  let : HasCentralRadical ℝ (Tangent G) :=
    original_geometric_borel_hasCentralRadical G T B θ a Y cA m logA h
  let : IsTriangularizable ℝ a (Tangent G) :=
    original_geometric_borel_isTriangularizable G T B θ a Y cA m logA h
  let derivedCartan := aD
  let : derivedCartan.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  let : IsTriangularizable ℝ derivedCartan D :=
    Langlands.RootData.isTriangularizable_comap_ideal a D
  let : IsKilling ℝ D := isKilling_derivedSeries
  let parameters := exists_derivedCartan_positive_parameter a Y hreg cA
  let rootIndex := parameters.choose
  let rootData := parameters.choose_spec
  let base := rootData.choose
  let baseData := rootData.choose_spec
  let coordinate := baseData.choose
  let pairing := IsKilling.rootSystem derivedCartan
  let roots := OriginalSpherical.positiveRoots G T a Y cA
  let compact := CompactMultiplicity Q K delta₀ rho₀
  let flat := Representation.IntertwiningMap
    ((rho₀).comp ((Q).subgroupOf K).subtype)
      (Representation.trivial ℂ ((Q).subgroupOf K) ℂ)
  let changeSubgroup := compactMultiplicitySubgroupOfEquiv Q K rho₀
  let longest := (exists_chamber_reversing_weyl_element pairing base).choose
  have hlongest := (exists_chamber_reversing_weyl_element pairing base).choose_spec
  have hparam := baseData.choose_spec
  have hroot := hparam.1
  have hcoordinate := hparam.2.2
  obtain ⟨E, he⟩ := OriginalSpherical.exists_frobenius_identification G T B θ a Y cA m logA h
  obtain ⟨targetParameter, L, c, h13⟩ :=
    section13_spherical_standard_intertwiners G T B θ a Y cA m logA h hreg E he
  rcases h13 with ⟨hLie, h13_10_ordinary, h13_10_form, h13_10_unitary, h13_12⟩
  let restriction (ξ : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ) : Module.End ℂ compact :=
    sphericalFrobeniusOperator (Chart G) Q K m logA roots rho₀ E ξ (targetParameter ξ) (L ξ)
  obtain ⟨nK₀, cK, hLK, hcompact, hs, hi, hK, hneg,
      φ, rot, Φ, hφ, hrot, hΦ, hdΦ, nR, R, hR, hRi⟩ :=
    (exists_original_geometric_normalized_roots G T B θ a Y cA m logA h).2
  let := cK
  let := hLK
  let := hcompact
  obtain ⟨sourceSimple, targetSimple, simpleOperator, hSimple⟩ :=
    h13_12 nK₀ cK hLK hcompact hK hs hi φ rot hφ hrot
  let simple (i : base.support) (z : ℂ) : Module.End ℂ flat :=
    changeSubgroup.conj (sphericalFrobeniusOperator (Chart G) Q K m logA roots rho₀ E
      (sourceSimple i z) (targetSimple i z) (simpleOperator i z))
  have hsimple (i : base.support) : IsNormalizedRankOneMultiplicityFamily
      ((Q).subgroupOf K) (rot (rootIndex.symm i)) rho₀
        (Representation.trivial ℂ K ℂ) 0 (simple i) :=
    original_simple_integral_family_of_frobenius (Chart G) Q K m logA roots rho₀ E he
      (sourceSimple i) (targetSimple i) (simpleOperator i) (rot (rootIndex.symm i))
      (hSimple.2.1 i) (hSimple.2.2.1 i)
  have hfactor := hSimple.2.2.2
  let lift (q : Dual ℝ derivedCartan) :=
    (exists_original_real_parameter_zero_center a cA q).choose
  have hliftSpec (q : Dual ℝ derivedCartan) :=
    (exists_original_real_parameter_zero_center a cA q).choose_spec
  have hliftReal (q : Dual ℝ derivedCartan) (X) : (lift q X).im = 0 := (hliftSpec q).1 X
  have hlift (q : Dual ℝ derivedCartan) (H : derivedCartan) :
      lift q (coordinate H) = (q H : ℂ) := by
    rw [hcoordinate H]
    exact (hliftSpec q).2.1 H
  let realFactors (i : base.support) (z : ℂ) : Module.End ℂ compact :=
    changeSubgroup.symm.conj (simple i z)
  have hmer (i : base.support) (f : compact) (v : ℂ ⊗[ℝ] D) :
      MeromorphicOn (fun z : ℂ ↦ realFactors i z f v) Set.univ :=
    (hsimple i).1 (changeSubgroup f) v
  have hroot' (β : derivedCartan.root) (X : derivedCartan) :
      β.1 X = (rootIndex.symm β).1 ⟨X.1.1, X.2⟩ := by
    exact (congrArg (fun β' : derivedCartan.root ↦ β'.1 X)
      (rootIndex.apply_symm_apply β)).symm.trans (hroot (rootIndex.symm β) X)
  have hfix := original_geometric_borel_fixes_derived_cartan G T B θ a Y cA m logA h
  have hCartan : HasFiniteCartanReflectionFactors pairing c (fun i : base.support ↦ i.val)
      realFactors :=
    exists_derived_adjoint_cartan_factors
      (G := pt ⟶ G.X) (R := Matrix (Fin nR) (Fin nR) ℝ)
      (IG := Chart G) («K» := cartanFixedSubgroup θ) (IK := 𝓘(ℝ, Fin nK₀ → ℝ))
      (R₀ := R) (hR := hR) (hRi := hRi) (a := a) Q hfix c θ hs hi hneg
      (fun i : base.support ↦ rootIndex.symm i.val) (fun i ↦ i.val)
      (fun i ↦ hroot' i.val) φ hφ rot hrot Φ hΦ hdΦ simple hsimple pairing rfl
  let zeroCenter (ξ : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ) :=
    ∀ z : center ℝ (Tangent G), ξ (cA ⟨z, Langlands.RootData.center_le_of_isCartanSubalgebra a z.property⟩) = 0
  change SphericalFPP (F := Model G) Q K m logA roots (base.support.image (coordinate ∘ pairing.coroot))
  exact sphericalFPP_of_multiplicity_forms (F := Model G) Q K rho₀ m logA roots pairing
    (fun _ _ ↦ rfl) base coordinate lift hliftReal hlift zeroCenter (fun q ↦ (hliftSpec q).2.2)
    c longest hlongest realFactors hmer hCartan restriction hfactor h13_10_ordinary
    h13_10_form h13_10_unitary

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.sphericalFPP
