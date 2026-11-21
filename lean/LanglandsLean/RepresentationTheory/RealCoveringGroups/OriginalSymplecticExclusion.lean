import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanCenterBound
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticAlgebraicIsogeny

/-! # The named symplectic exclusion in corrected Lemma 5.1(1) -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure
  originalGlobalCharactersAlgebraicGroup originalGlobalCharactersFinite

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The type C comparison gives the named symplectic group under the
original Section 5 hypotheses.

Blueprint: unitary_shimura.original_symplectic_exclusion
-/
theorem nonempty_original_symplecticMulHomeomorph_of_antiFixed_cartan_type
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    {r : ℕ} (hr : 0 < r)
    (hType : ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] [LieAlgebra.IsSimple ℝ (Tangent G)]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
      (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
      (_ : ∀ x : a, mulAutDifferential θ hs hsi (x : Tangent G) = -(x : Tangent G)),
      ∃ b : (IsKilling.rootSystem a).Base,
        TauCeti.HasCartanType (IsKilling.rootSystem a) b (.C r)) :
    Nonempty ((S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ) := by
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  have hdet : (TauCeti.DynkinType.C r).cartanMatrix.det = 2 := by
    rw [TauCeti.DynkinType.cartanMatrix_C, CartanMatrix.C_det hr]
  obtain ⟨a, ha, htri, hsl, b, hb, hfin, hcard⟩ :=
    exists_original_antiFixed_cartan_and_card_complexCenter_le_two
      G ϑ hϑ θ hθ hc C hp hG B₀ hB (.C r) hdet hType
  letI := ha
  letI := htri
  letI := hsl
  letI := hfin
  exact nonempty_symplecticMulHomeomorph_of_hasCartanType_of_card_complexCenter_le
    G hG.isAlgebraicallySimplyConnected hr b hb hcard

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The type C comparison gives the named symplectic group under the
original Section 5 hypotheses.

Blueprint: unitary_shimura.original_symplectic_exclusion
-/
theorem nonempty_original_symplecticMulHomeomorph_of_cartan_type
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    {r : ℕ} (hr : 0 < r)
    (hType : ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] [LieAlgebra.IsSimple ℝ (Tangent G)],
      ∃ b : (IsKilling.rootSystem a).Base,
        TauCeti.HasCartanType (IsKilling.rootSystem a) b (.C r)) :
    Nonempty ((S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ) :=
  nonempty_original_symplecticMulHomeomorph_of_antiFixed_cartan_type
    G ϑ hϑ θ hθ hc C hp hG B₀ hB hr (by
      intro a _ _ _ _ _ _
      exact hType a)

end Langlands.RealCoveringGroups
