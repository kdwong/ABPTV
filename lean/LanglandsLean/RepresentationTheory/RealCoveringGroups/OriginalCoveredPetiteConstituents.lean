import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveredPetiteConstituentsFromTableSix
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalTypeBTableSix

/-! Proposition 12.11 on the original connected nonlinear cover. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule
open RealCoveringGroup RootPairing Representation Matrix CliffordAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "V" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "J" G:arg => 𝓘(ℝ, V G)
local notation "Lie[" G "]" => GroupLieAlgebra (J G) (S ⟶ Grp.X G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
  (C : AlgebraicDoubleCover (S ⟶ G.X) E)
  (B₀ : Subobject G)

private local instance : FiniteDimensional ℝ Lie[G] := inferInstanceAs (FiniteDimensional ℝ (V G))
private local instance : IsAlgebraicGroup G.X.left (Spec R) :=
  { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
private local instance {H : Type*} [Group H] (δ : FDRep ℂ H) : Module ℝ δ :=
  Module.restrictScalars ℝ ℂ δ
private local instance {H : Type*} [Group H] (δ : FDRep ℂ H) : IsScalarTower ℝ ℂ δ :=
  IsScalarTower.restrictScalars ℝ ℂ δ

local notation "B" => subgroupSchemePoints G B₀ S
local notation "A" => borelThetaIntersection θ B
local notation "M" => compactCartanIntersection θ B
local notation "K" => cartanFixedSubgroup θ
local notation "Ac" => C.preimage A
local notation "Mc" => C.preimage M
local notation "Kc" => C.preimage K
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
local notation "W" => ↥N ⧸ (Ac).subgroupOf N

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- ABPTV, Proposition 12.11. On the original connected nonlinear double
cover of a split classical or simply laced group, the Weyl constituents for
each irreducible genuine pseudospherical inducing type are exactly the
irreducible petite Weyl representations. The Cartan type is specified by
a splitting Cartan negated by the given Cartan involution.
Blueprint: unitary_shimura.original_petite_weyl_constituents
-/
theorem originalCovered_proposition1211
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (t : TauCeti.DynkinType)
    (hScope : t.IsSimplyLaced ∨ (∃ n : ℕ, t = .B (n + 2)) ∨ (∃ n : ℕ, t = .C (n + 1)))
    (hType :
      letI : LieAlgebra.IsSimple ℝ Lie[G] :=
        isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
          (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
      letI : IsKilling ℝ Lie[G] := inferInstance
      ∃ (a₀ : LieSubalgebra ℝ Lie[G]) (ha₀ : a₀.IsCartanSubalgebra)
        (htri₀ : IsTriangularizable ℝ a₀ Lie[G])
        (hs₀ : ContMDiff (J G) (J G) ∞ θ) (hi₀ : ContMDiff (J G) (J G) ∞ θ.symm),
        letI := ha₀
        letI := htri₀
        (∀ x : a₀, mulAutDifferential θ hs₀ hi₀ (x : Lie[G]) = -(x : Lie[G])) ∧
          ∃ b₀ : (IsKilling.rootSystem a₀).Base, TauCeti.HasCartanType (IsKilling.rootSystem a₀) b₀ t) :
    OriginalCoveredPetiteConstituentEquality G θ C B₀ :=
  originalCoveredPetiteConstituentEquality_of_cartanType G ϑ hϑ θ hθ hc C B₀ hp hG hB
    (fun n eB ↦ exists_original_typeB_petiteWeylConstituents G ϑ hϑ θ hθ hc C B₀ hp hG hB (n := n) eB)
    t hScope hType

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Proposition 12.11 on the prescribed split Cartan and compact subgroup.
The Cartan type is that of the normalized family used to form the
constituent set. Its quarter turns determine the Weyl identification.
Blueprint: unitary_shimura.original_petite_weyl_constituents
-/
theorem originalCovered_proposition1211_for_normalized_family
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    [IsKilling ℝ Lie[G]] {nA nK : ℕ}
    [ChartedSpace (Fin nA → ℝ) A] [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    [ChartedSpace (Fin nK → ℝ) Kc] [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Kc] [CompactSpace Kc]
    {a : LieSubalgebra ℝ Lie[G]} [a.IsCartanSubalgebra]
    {hs : ContMDiff (J G) (J G) ∞ θ} {hi : ContMDiff (J G) (J G) ∞ θ.symm}
    {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]} {rot : a.root → ℝ → Kc}
    (hR : IsNormalizedRootFamily (IG := J G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C B K M θ hs hi a φ rot)
    (t : TauCeti.DynkinType)
    (hScope : t.IsSimplyLaced ∨ (∃ n : ℕ, t = .B (n + 2)) ∨ (∃ n : ℕ, t = .C (n + 1))) :
    letI : IsTriangularizable ℝ a Lie[G] := hR.2.2.2.2.1
    let Q := IsKilling.rootSystem a
    let IK := 𝓘(ℝ, Fin nK → ℝ)
    ∀ (b₀ : Q.Base), TauCeti.HasCartanType Q b₀ t →
      ∃ (w : W ≃* Q.weylGroup) (v : a.root → ↥N),
        (∀ α, (v α : E) = (rot α (Real.pi / 2) : E)) ∧
        (∀ α, w (QuotientGroup.mk (v α)) = weylGroup.ofIdx Q α) ∧
        ∀ (b : Q.Base) (δ : FDRep ℂ Mc), (preimageCover C M).IsGenuine δ.ρ →
          IsPseudosphericalMType hR δ.ρ →
          ∃ (κ : Representation ℂ Kc δ)
            (hκ : IsSmoothFiniteRepresentation (I := IK) inferInstance κ)
            (hδ : κ.comp (coveredCartanInclusion hR) = δ.ρ),
            HasRepresentationLevelAtMost _ κ hκ (compactRootVectors hR) (1 / 2) ∧
              petiteWeylConstituents (IK := IK) Ac Kc (compactRootVectors hR) δ.ρ hδ =
                petiteIrreducibleWeylTypes Ac Kc Q b w := by
  intro Q IK b₀ hb₀
  let hTri : IsTriangularizable ℝ a Lie[G] := hR.2.2.2.2.1
  letI := hTri
  have hNeg := negates_original_splitCartan_lie G ϑ hϑ θ hθ hc B₀ hG hB hs hi hR.2.2.2.1
  have hProof := originalCovered_proposition1211 G ϑ hϑ θ hθ hc C B₀ hp hG hB t hScope
    ⟨a, inferInstance, hTri, hs, hi, hNeg, b₀, hb₀⟩
  exact OriginalCoveredPetiteConstituentEquality.for_normalized_family
    G ϑ hϑ θ hθ hc C B₀ hG hB hProof hR

end Langlands.RealCoveringGroups
