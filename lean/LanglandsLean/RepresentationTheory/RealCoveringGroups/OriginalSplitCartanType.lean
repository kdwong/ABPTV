import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCompactConjugacy
import TauCeti.LinearAlgebra.RootSystem.DynkinType

/-! # The common type of the original involution-negated splitting Cartans -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "L" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)

local instance cartanTypeFinite (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom] :
    FiniteDimensional ℝ (L G) := inferInstanceAs (FiniteDimensional ℝ (Model G))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The Cartan type transports between two splitting Cartans negated by
the given involution under the original compact-real-form hypothesis.

Blueprint: unitary_shimura.original_split_cartan_type
-/
theorem exists_hasCartanType_of_original_antiFixedCartan
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [IsKilling ℝ (L G)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (a b : LieSubalgebra ℝ (L G)) [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (L G)] [IsTriangularizable ℝ b (L G)]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : L G) = -(X : L G))
    (hb : ∀ X : b, mulAutDifferential θ hs hi (X : L G) = -(X : L G))
    (Δ : (IsKilling.rootSystem a).Base) (t : TauCeti.DynkinType)
    (ht : TauCeti.HasCartanType (IsKilling.rootSystem a) Δ t) :
    ∃ Δ' : (IsKilling.rootSystem b).Base,
      TauCeti.HasCartanType (IsKilling.rootSystem b) Δ' t := by
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsAlgebraicGroup G.X.left (Spec R) :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  obtain ⟨hrad, _, _, ρ, hρ, hρi, hρθ⟩ :=
    exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc
  let := hrad
  obtain ⟨u, _, hu⟩ := exists_compactIdentity_lieAdjoint_maps_splitCartan θ hs hi ρ hρ hρi hρθ
    a b ha hb (fun X Y ↦ congrArg Subtype.val (trivial_lie_zero a a X Y))
      (fun X Y ↦ congrArg Subtype.val (trivial_lie_zero b b X Y))
  obtain ⟨F, _, _, _⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv a b
    (LieGroups.lieAdjointEquiv (I := Chart G) (u : S ⟶ G.X)) hu
  exact ⟨Δ.map F, ht.map F⟩

end Langlands.RealCoveringGroups
