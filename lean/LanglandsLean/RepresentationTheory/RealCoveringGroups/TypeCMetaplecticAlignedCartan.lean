import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticGroupCartanCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.

# The split Cartan under an aligned symplectic isomorphism
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]

local notation "Tangent" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

local instance metaplecticSplitCartanTangentFinite : FiniteDimensional ℝ Tangent :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- An aligned symplectic isomorphism identifies the real points of the
specified split torus with the full diagonal subgroup. -/
theorem symplectic_equiv_image_original_splitCartan
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R)))) {n : ℕ}
    (e : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin n) ℝ)
    (d : Tangent ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin n) ℝ)
    (hExp : ∀ (X : Tangent) (t : ℝ), (e (lieGroupExp (I := Chart G) (t • X)) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = NormedSpace.exp (t • (d X).val))
    (a : LieSubalgebra ℝ Tangent) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Tangent]
    (hd : ∀ X, X ∈ a ↔ (d X).val.IsDiag) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
      (show (S ⟶ T.X) →* (S ⟶ G.X) from ((yonedaGrp.map P.arrow).app (op S)).hom)).toLinearMap.range =
      a.toSubmodule →
    ∀ x : S ⟶ G.X, x ∈ subgroupSchemePoints G P S ↔
      e x ∈ symplecticDiagonalMatrixSubgroup (Fin n) := by
  classical
  dsimp only
  let T := (P : Grp (Over (Spec R)))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  let : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  intro ha x
  let M := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  have hcent (Y : Tangent) (hY : Y ∈ a) (hx : x ∈ subgroupSchemePoints G P S) :
      Commute x (lieGroupExp (I := Chart G) Y) := by
    have hh := mem_algebraicCentralizer_exp_splitTorus P.arrow hT Y (ha.symm ▸ hY)
    obtain ⟨y, rfl⟩ := (mem_subgroupSchemePoints_iff G P S x).mp hx
    let Q := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) Y)
    obtain ⟨u, hu⟩ := (mem_subgroupSchemePoints_iff G Q T.X P.arrow.hom.hom).mp hh
    have hy : y ≫ P.arrow.hom.hom ∈ subgroupSchemePoints G Q S :=
      (mem_subgroupSchemePoints_iff G Q S _).mpr
        ⟨y ≫ u, by rw [Category.assoc, hu]⟩
    rw [subgroupSchemePoints_algebraicRealPointCentralizer,
      Subgroup.mem_centralizer_singleton_iff] at hy
    exact hy
  constructor
  · intro hx
    apply (mem_symplecticDiagonalMatrixSubgroup_iff_commutes_diagonal_lie (e x)).mpr
    intro Z hZ hdiag
    let X := d.symm ⟨Z, hZ⟩
    have hX : d X = ⟨Z, hZ⟩ := d.apply_symm_apply _
    have hXa : X ∈ a := (hd X).mpr (hX.symm ▸ hdiag)
    have he (t : ℝ) : (e x : M) * NormedSpace.exp (t • Z) =
        NormedSpace.exp (t • Z) * (e x : M) := by
      have ht := (hcent (t • X) (a.smul_mem t hXa) hx).map e.toMonoidHom
      have hh := congrArg (fun g : Matrix.symplecticGroup (Fin n) ℝ ↦ (g : M)) ht.eq
      change (e x : M) * (e (lieGroupExp (I := Chart G) (t • X)) : M) =
        (e (lieGroupExp (I := Chart G) (t • X)) : M) * (e x : M) at hh
      simpa only [hExp, hX] using hh
    have hz := hasDerivAt_exp_smul_const Z (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hz
    exact (hz.const_mul (e x : M)).unique ((funext he).symm ▸ hz.mul_const (e x : M))
  · intro hx
    have hf (α : a.root) : ∃ y : a, (α.1 : a →ₗ[ℝ] ℝ) y ≠ 0 := by
      by_contra! hz
      exact a.isNonZero_coe_root α (funext hz)
    obtain ⟨Y, hY⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun α : a.root ↦ (α.1 : a →ₗ[ℝ] ℝ)) hf
    have hreg := algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots
      P hP hT a ha Y hY
    have hZ : (d Y).val.IsDiag := (hd Y).mp Y.property
    have hD : (e (lieGroupExp (I := Chart G) (Y : Tangent)) : M).IsDiag := by
      rw [← one_smul ℝ (Y : Tangent), hExp, one_smul, ← hZ.diagonal_diag, Matrix.exp_diagonal]
      exact Matrix.isDiag_diagonal _
    rw [← hreg, subgroupSchemePoints_algebraicRealPointCentralizer,
      Subgroup.mem_centralizer_singleton_iff]
    have hdx : (e x : M).IsDiag := hx
    change x * lieGroupExp (I := Chart G) (Y : Tangent) =
      lieGroupExp (I := Chart G) (Y : Tangent) * x
    apply e.injective
    rw [map_mul, map_mul]
    apply Subtype.ext
    change (e x : M) * (e (lieGroupExp (I := Chart G) (Y : Tangent)) : M) =
      (e (lieGroupExp (I := Chart G) (Y : Tangent)) : M) * (e x : M)
    rw [← hdx.diagonal_diag, ← hD.diagonal_diag]
    exact (Matrix.commute_diagonal _ _).eq

end Langlands.RealCoveringGroups

