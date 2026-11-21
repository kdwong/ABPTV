import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSymplecticExclusion
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixKilling
import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths

/-! The Cartan type comparison on the prescribed split real group. -/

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

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- A split Cartan of the indicated type determines the simply laced,
type B, or symplectic alternative used in Proposition 12.11. -/
theorem originalCoveredPetiteCartanAlternatives_of_cartanType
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
    letI : LieAlgebra.IsSimple ℝ Lie[G] :=
      isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
        (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
    letI : IsKilling ℝ Lie[G] := inferInstance
    ((∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
      (hs : ContMDiff (J G) (J G) ∞ θ) (hi : ContMDiff (J G) (J G) ∞ θ.symm),
      (∀ x : a, mulAutDifferential θ hs hi (x : Lie[G]) = -(x : Lie[G])) →
        ∀ i j : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j) ∨
     (∃ n : ℕ, Nonempty (typeB (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G])) ∨
     (∃ n : ℕ, Nonempty ((S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (n + 1)) ℝ))) := by
  classical
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  letI : LieAlgebra.IsSimple ℝ Lie[G] :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
      (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
  obtain ⟨a₀, ha₀, htri₀, hs₀, hi₀, hneg₀, b₀, hb₀⟩ := hType
  letI := ha₀
  letI := htri₀
  have hTypeFor (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
      (hs : ContMDiff (J G) (J G) ∞ θ) (hi : ContMDiff (J G) (J G) ∞ θ.symm)
      (hneg : ∀ x : a, mulAutDifferential θ hs hi (x : Lie[G]) = -(x : Lie[G])) :
      ∃ b : (IsKilling.rootSystem a).Base, TauCeti.HasCartanType (IsKilling.rootSystem a) b t :=
    exists_hasCartanType_of_original_antiFixedCartan G ϑ hϑ θ hθ hc hs hi a₀ a
      (fun x ↦ hneg₀ x) hneg b₀ t hb₀
  rcases hScope with hLaced | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · left
    intro a ha htri hs hi hneg i j
    letI := ha
    letI := htri
    letI : Nonempty a.root := ⟨i⟩
    obtain ⟨b, hb⟩ := hTypeFor a hs hi hneg
    exact Langlands.RootData.rootLength_eq_of_hasCartanType_isSimplyLaced
      (IsKilling.rootSystem a) b hb hLaced ((IsKilling.rootSystem a).posRootForm ℤ) i j
  · right
    left
    obtain ⟨d, _⟩ := exists_lieEquiv_typeB_map_cartan_of_hasCartanType (by omega) b₀ hb₀
    exact ⟨n, ⟨d.symm⟩⟩
  · right
    right
    exact ⟨n, nonempty_original_symplecticMulHomeomorph_of_antiFixed_cartan_type
      G ϑ hϑ θ hθ hc C hp hG B₀ hB (by omega) (by
        intro a _ _ _ hs hi hneg
        exact hTypeFor a hs hi hneg)⟩

end Langlands.RealCoveringGroups
