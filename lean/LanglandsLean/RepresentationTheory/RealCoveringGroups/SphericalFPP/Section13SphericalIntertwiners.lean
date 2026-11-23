import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalMultiplicityFPP
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalGeometricParameters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalSimpleIntegral

/-! # The normalized spherical intertwiners of Section 13

Theorem 13.10 gives the Hermitian form and the necessary positivity
criterion on the distinguished spherical constituent. Formula (13.12)
gives reduced factorization. The simple operators are specified by the
normalized rank-one integral. Their Cartan restrictions are proved in
`DerivedAdjointCartanFactors`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Representation
open MeasureTheory Module RootPairing TauCeti Matrix Filter
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori Langlands.RootData
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator
open scoped ComplexOrder Classical Topology

namespace Langlands.RealCoveringGroups

open scoped OriginalSplitReal

set_option quotPrecheck false
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing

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
local notation "gD" => derivedSeries ℝ (Tangent G) 1
local notation "rho₀" => complexifiedDerivedAdjoint (I := Chart G) (cartanFixedSubgroup θ).subtype
local notation "delta₀" => Representation.trivial ℂ ↥(Q ⊓ K) ℂ

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 1600000 in
/-- The normalized spherical intertwiners, their ordinary values and long form
(Theorem 13.10), and their reduced factorization (13.12). -/
axiom section13_spherical_standard_intertwiners :
    let roots := OriginalSpherical.positiveRoots G T a Y cA
    let principal := fun ν : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ ↦
      normalizedPrincipalSeries (Chart G) Q K m logA delta₀ roots ν
    let : ∀ ν, AddCommGroup (principal ν).toSubmodule :=
      fun ν ↦ Submodule.addCommGroup (R := ℂ) (principal ν).toSubmodule
    let differential := fun ν : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ ↦
      normalizedPrincipalSeriesLieAction (Chart G) Q K m logA delta₀ roots ν
    letI := original_geometric_borel_hasCentralRadical G T B θ a Y cA m logA h
    letI := original_geometric_borel_isTriangularizable G T B θ a Y cA m logA h
    let derivedCartan := a.comap (gD).incl
    letI : derivedCartan.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
    letI : IsTriangularizable ℝ derivedCartan gD :=
      Langlands.RootData.isTriangularizable_comap_ideal a gD
    letI : IsKilling ℝ gD := isKilling_derivedSeries
    let parameters := exists_derivedCartan_positive_parameter a Y hreg cA
    let rootIndex := parameters.choose
    let rootData := parameters.choose_spec
    let base := rootData.choose
    let baseData := rootData.choose_spec
    let coordinate := baseData.choose
    let pairing := IsKilling.rootSystem derivedCartan
    let compact := CompactMultiplicity Q K delta₀ rho₀
    let flat := Representation.IntertwiningMap
      ((rho₀).comp ((Q).subgroupOf K).subtype)
        (Representation.trivial ℂ ((Q).subgroupOf K) ℂ)
    let changeSubgroup := compactMultiplicitySubgroupOfEquiv Q K rho₀
    let longest := (exists_chamber_reversing_weyl_element pairing base).choose
    ∀ E : ∀ ν : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ,
      (rho₀).IntertwiningMap (principal ν).toRepresentation ≃ₗ[ℂ] compact,
    (∀ ν f v, E ν f v = (f v).val.val (1 : pt ⟶ G.X)) →
    ∃ (targetParameter : (Model (T : Grp (Over S)) →ₗ[ℝ] ℂ) →
        Model (T : Grp (Over S)) →ₗ[ℝ] ℂ)
      (L : ∀ ν, (principal ν).toRepresentation.IntertwiningMap
        (principal (targetParameter ν)).toRepresentation)
      (c : InnerProductSpace.Core ℂ compact),
    let restriction (ν : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ) : Module.End ℂ compact :=
      sphericalFrobeniusOperator (Chart G) Q K m logA roots rho₀ E ν (targetParameter ν) (L ν)
    let realParameter := fun ν : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ ↦
      Complex.reLm.comp (ν.comp coordinate)
    (∀ ν (X : ℂ ⊗[ℝ] Tangent G) (v : (principal ν).toSubmodule),
      L ν (differential ν X v) = differential (targetParameter ν) X (L ν v)) ∧
    HasSphericalOrdinaryValues Q K rho₀ pairing base coordinate restriction ∧
    IsHermitianSphericalLongForm pairing base coordinate
      (fun ξ ↦ ∀ z : center ℝ (Tangent G), ξ (cA ⟨z, center_le_of_isCartanSubalgebra a z.property⟩) = 0)
      c longest restriction ∧
    (∀ ξ : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ, (∀ X, (ξ X).im = 0) →
      (∀ i : base.support, 0 ≤ (ξ (coordinate (pairing.coroot i))).re) →
      SphericalPrincipalSeriesUnitarizable (F := Model G) Q K m logA roots ξ →
      longest • realParameter ξ = -(realParameter ξ) ∧
        ∀ f : compact, 0 ≤ c.inner f (restriction ξ f)) ∧
    (∀ (nK : ℕ) (cK : ChartedSpace (Fin nK → ℝ) K), letI := cK
      ∀ hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ K, letI := hLK
      ∀ hcompact : CompactSpace K, letI := hcompact
      ∀ (_hK : ContMDiff 𝓘(ℝ, Fin nK → ℝ) (Chart G) ∞ (cartanFixedSubgroup θ).subtype)
        (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
        (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
        (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
        (rot : a.root → ℝ → K),
      (∀ α, IsNormalizedRootHom (IG := Chart G) (IC := 𝓘(ℝ, Fin nK → ℝ))
        a (cartanFixedSubgroup θ).subtype θ hs hi α (φ α)) →
      (∀ α, IsNormalizedRootRotation (IG := Chart G) (IK := 𝓘(ℝ, Fin nK → ℝ))
        (cartanFixedSubgroup θ).subtype (φ α) (rot α)) →
      ∃ (sourceSimple targetSimple : base.support → ℂ → Model (T : Grp (Over S)) →ₗ[ℝ] ℂ)
        (simpleOperator : ∀ (i : base.support) (z : ℂ),
          (principal (sourceSimple i z)).toRepresentation.IntertwiningMap
            (principal (targetSimple i z)).toRepresentation),
      let simple (i : base.support) (z : ℂ) : Module.End ℂ flat :=
        changeSubgroup.conj (sphericalFrobeniusOperator (Chart G) Q K m logA roots rho₀ E
          (sourceSimple i z) (targetSimple i z) (simpleOperator i z))
      (∀ (i : base.support) (z : ℂ) (X : ℂ ⊗[ℝ] Tangent G)
        (v : (principal (sourceSimple i z)).toSubmodule),
        simpleOperator i z (differential (sourceSimple i z) X v) =
          differential (targetSimple i z) X (simpleOperator i z v)) ∧
      (∀ (i : base.support) (f : flat) (v : ℂ ⊗[ℝ] gD),
        MeromorphicOn (fun z : ℂ ↦ simple i z f v) Set.univ) ∧
      (∀ (i : base.support) (s : ℝ), 0 < s →
        ∀ (f : (principal (sourceSimple i (s : ℂ))).toSubmodule) (u : K),
        (((simpleOperator i (s : ℂ)).toLinearMap.toFun f).val.val (u : pt ⟶ G.X)) =
          (centeredSineKernelMoment s 0)⁻¹ •
            (Representation.trivial ℂ K ℂ) (rot (rootIndex.symm i) (-(Real.pi / 2)))
              (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
                f.val.val ((rot (rootIndex.symm i) t * u : K) : pt ⟶ G.X))) ∧
      HasSphericalReducedFactorization pairing base coordinate longest
        (fun i z ↦ changeSubgroup.symm.conj (simple i z)) restriction)

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.section13_spherical_standard_intertwiners
