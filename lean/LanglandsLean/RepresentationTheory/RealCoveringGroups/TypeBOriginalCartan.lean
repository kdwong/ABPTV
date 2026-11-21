import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixInvolution
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixRootSystem
import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity

/-!
# Type B of the original Cartan

The compatible split-Cartan conjugacy corrects a Lie isomorphism with the
split odd orthogonal algebra so that it matches the two split Cartans.
The corrected isomorphism transports the actual root pairing.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure
attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan

private theorem lie_eq_zero_of_typeBCartan_antiFixed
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

local instance originalTypeBTopologicalGroup : IsTopologicalGroup (S ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Chart G) ∞

local instance originalTypeBFinite : FiniteDimensional ℝ L :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The prescribed Cartan and Cartan involution of the original real group
are matched simultaneously by an odd orthogonal Lie isomorphism.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem exists_typeBLieEquiv_matching_originalCartan
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    {r : ℕ} (e₀ : typeB (Fin r) ℝ ≃ₗ⁅ℝ⁆ L)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : L) = -(X : L)) :
    ∃ e : typeB (Fin r) ℝ ≃ₗ⁅ℝ⁆ L,
      (∀ X, e (typeBMatrixInvolution X) = mulAutDifferential θ hs hi (e X)) ∧
        (typeBDiagonalCartan : LieSubalgebra ℝ (typeB (Fin r) ℝ)).map e.toLieHom = a := by
  classical
  let M := ↥(typeB (Fin r) ℝ)
  let c : LieSubalgebra ℝ M := typeBDiagonalCartan
  let ξ : M ≃ₗ⁅ℝ⁆ M := typeBMatrixInvolution
  let : FiniteDimensional ℝ M := inferInstanceAs (FiniteDimensional ℝ (typeB (Fin r) ℝ))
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
  have hpos : (cartanForm (derivedLieEquiv ξ)).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_matrix ξ typeBMatrixFaithfulLieHom
      typeBMatrixFaithfulLieHom_injective typeBMatrixFaithfulLieHom_involution
  obtain ⟨_, _, d, ρ, hρ, hρi, hρθ⟩ :=
    exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc
  obtain ⟨_, _, e, _, _, _, hinvMap, hmap⟩ :=
    exists_original_localLieEquiv_matching_cartan θ hs hi hinv ρ hρ hρi hρθ
      ξ typeBMatrixInvolution_involutive hpos c a typeBMatrixInvolution_apply_diagonal ha
      (lie_eq_zero_of_typeBCartan_antiFixed c ξ typeBMatrixInvolution_apply_diagonal)
      (lie_eq_zero_of_typeBCartan_antiFixed a (mulAutDifferential θ hs hi) ha) e₀
  exact ⟨e, hinvMap, hmap⟩

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- A Lie isomorphism with the standard split odd orthogonal algebra
identifies the type of the original splitting Cartan negated by the given
Cartan involution.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem exists_hasCartanType_B_of_original_orthogonal_lieEquiv
    [IsKilling ℝ L] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    {r : ℕ} (hr : 0 < r) (e₀ : typeB (Fin r) ℝ ≃ₗ⁅ℝ⁆ L)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : L) = -(X : L)) :
    ∃ b : (IsKilling.rootSystem a).Base,
      TauCeti.HasCartanType (IsKilling.rootSystem a) b (.B r) := by
  obtain ⟨e, _, hmap⟩ :=
    exists_typeBLieEquiv_matching_originalCartan G ϑ hϑ θ hθ hc hs hi e₀ a ha
  let c : LieSubalgebra ℝ (typeB (Fin r) ℝ) := typeBDiagonalCartan
  let : IsKilling ℝ (typeB (Fin r) ℝ) := isKilling_of_equiv e.symm
  obtain ⟨b, hb⟩ := exists_hasCartanType_typeBDiagonalCartan hr
  obtain ⟨E, _, _, _⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv c a e hmap
  exact ⟨b.map E, hb.map E⟩

end Langlands.RealCoveringGroups
