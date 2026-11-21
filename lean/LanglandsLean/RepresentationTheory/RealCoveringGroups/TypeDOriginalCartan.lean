import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeDMatrixRootSystem
import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity

/-!
# Type B of the original Cartan

The compatible split-Cartan conjugacy corrects a Lie isomorphism with the
split even orthogonal algebra so that it matches the two split Cartans.
The corrected isomorphism transports the actual root pairing.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing
attribute [local instance] isCartanSubalgebra_typeDDiagonalCartan
  isTriangularizable_typeDDiagonalCartan

private theorem lie_eq_zero_of_typeDCartan_antiFixed
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] (a : LieSubalgebra ℝ L)
    (θ : L ≃ₗ⁅ℝ⁆ L) (h : ∀ X : a, θ (X : L) = -(X : L)) (X Y : a) :
    ⁅(X : L), (Y : L)⁆ = 0 := by
  have hfix : θ ⁅(X : L), (Y : L)⁆ = ⁅(X : L), (Y : L)⁆ := by
    rw [θ.map_lie, h X, h Y, neg_lie, lie_neg, neg_neg]
  have hneg := h ⟨⁅(X : L), (Y : L)⁆, a.lie_mem X.property Y.property⟩
  have heq := hfix.symm.trans hneg
  have htwo : (2 : ℝ) • ⁅(X : L), (Y : L)⁆ = 0 := by
    simpa only [two_smul, neg_add_cancel] using
      congrArg (fun Z : L ↦ Z + ⁅(X : L), (Y : L)⁆) heq
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "L" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

local instance originalTypeDTopologicalGroup : IsTopologicalGroup (S ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Chart G) ∞

local instance originalTypeDFinite : FiniteDimensional ℝ L :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The prescribed Cartan and Cartan involution of the original real group
are matched simultaneously by an even orthogonal Lie isomorphism.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_typeDLieEquiv_matching_originalCartan
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    {r : ℕ} (e₀ : typeD (Fin r) ℝ ≃ₗ⁅ℝ⁆ L)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : L) = -(X : L)) :
    ∃ e : typeD (Fin r) ℝ ≃ₗ⁅ℝ⁆ L,
      (∀ X, e (typeDMatrixInvolution X) = mulAutDifferential θ hs hi (e X)) ∧
        (typeDDiagonalCartan : LieSubalgebra ℝ (typeD (Fin r) ℝ)).map e.toLieHom = a := by
  classical
  let M := ↥(typeD (Fin r) ℝ)
  let c : LieSubalgebra ℝ M := typeDDiagonalCartan
  let ξ : M ≃ₗ⁅ℝ⁆ M := typeDMatrixInvolution
  let : FiniteDimensional ℝ M := inferInstanceAs (FiniteDimensional ℝ (typeD (Fin r) ℝ))
  let : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hinv : Function.Involutive θ := by
    have hϑ' : ϑ.hom.hom ≫ ϑ.hom.hom = 𝟙 G.X :=
      congrArg (fun k : G ⟶ G ↦ k.hom.hom) hϑ
    intro x
    rw [hθ (θ x), hθ x, Category.assoc, hϑ', Category.comp_id]
  let i : M →ₗ⁅ℝ⁆ Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := (typeD (Fin r) ℝ).incl
  have hpos : (cartanForm (derivedLieEquiv ξ)).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_matrix ξ i Subtype.val_injective
      typeDMatrixInvolution_matrix
  obtain ⟨_, _, d, ρ, hρ, hρi, hρθ⟩ :=
    exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc
  obtain ⟨_, _, e, _, _, _, hinvMap, hmap⟩ :=
    exists_original_localLieEquiv_matching_cartan θ hs hi hinv ρ hρ hρi hρθ
      ξ typeDMatrixInvolution_involutive hpos c a typeDMatrixInvolution_apply_diagonal ha
      (lie_eq_zero_of_typeDCartan_antiFixed c ξ typeDMatrixInvolution_apply_diagonal)
      (lie_eq_zero_of_typeDCartan_antiFixed a (mulAutDifferential θ hs hi) ha) e₀
  exact ⟨e, hinvMap, hmap⟩

end Langlands.RealCoveringGroups
