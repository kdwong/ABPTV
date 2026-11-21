import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricMaximalityFromCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClosedRootSetCartanElement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.SplitBorelIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelStableSplitTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalExponentialTorus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# A compatible torus from a split Cartan

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

namespace Langlands.RealCoveringGroups

open Module.End

/-- A real linear family of commuting symmetric endomorphisms has a common
eigenbasis, and its eigenvalues on each basis vector are linear in the parameter. -/
theorem exists_basis_of_commuting_symmetric_family
    {A V : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (D : A →ₗ[ℝ] Module.End ℝ V)
    (hs : ∀ X, (D X).IsSymmetric)
    (hc : ∀ X Y, Commute (D X) (D Y)) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
      (w : Fin (Module.finrank ℝ V) → A →ₗ[ℝ] ℝ),
      ∀ i X, D X (b i) = w i X • b i := by
  classical
  let E (χ : A → ℝ) : Submodule ℝ V := ⨅ X, eigenspace (D X) (χ X)
  have hi : DirectSum.IsInternal E :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hs (fun X Y _ ↦ hc X Y)
  let c := hi.collectedBasis (fun χ ↦ Module.finBasis ℝ (E χ))
  let e := c.indexEquiv (Module.finBasis ℝ V)
  let b := c.reindex e
  let w (i : Fin (Module.finrank ℝ V)) : A →ₗ[ℝ] ℝ :=
    (b.coord i).comp ((LinearMap.applyₗ (b i)).comp D)
  refine ⟨b, w, fun i X ↦ ?_⟩
  have hb : b i ∈ E (e.symm i).1 := by
    simpa only [b, Module.Basis.reindex_apply] using
      hi.collectedBasis_mem (fun χ ↦ Module.finBasis ℝ (E χ)) (e.symm i)
  have hEig : D X (b i) = (e.symm i).1 X • b i :=
    mem_eigenspace_iff.mp ((iInf_le (fun Y ↦ eigenspace (D Y) ((e.symm i).1 Y)) X) hb)
  have hw : w i X = (e.symm i).1 X := by
    change b.coord i (D X (b i)) = (e.symm i).1 X
    simp [hEig, Module.Basis.coord_apply]
  rw [hw]
  exact hEig

/-- One real matrix change of basis diagonalizes every member of a
commuting linear family of real symmetric matrices. -/
theorem exists_diagonal_conjugation_of_commuting_symmetric_family
    {A : Type*} [AddCommGroup A] [Module ℝ A] {n : ℕ}
    (D : A →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ X, (D X).IsSymm) (hc : ∀ X Y, Commute (D X) (D Y)) :
    ∃ (Q : (Matrix (Fin n) (Fin n) ℝ)ˣ) (w : Fin n → A →ₗ[ℝ] ℝ),
      ∀ X, (Q : Matrix (Fin n) (Fin n) ℝ) * D X * (↑(Q⁻¹) : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun i ↦ w i X) := by
  let V := EuclideanSpace ℝ (Fin n)
  let b₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let e := Matrix.toLinAlgEquiv b₀
  let F : A →ₗ[ℝ] Module.End ℝ V := e.toLinearMap.comp D
  have hF (X : A) : (F X).IsSymmetric :=
    (Matrix.isSymmetric_toLin_iff _).mpr (Matrix.isHermitian_iff_isSymm.mpr (hs X))
  obtain ⟨c, u, hcu⟩ := exists_basis_of_commuting_symmetric_family F hF
    (fun X Y ↦ (hc X Y).map e.toMonoidHom)
  let s : Fin (Module.finrank ℝ V) ≃ Fin n := finCongr finrank_euclideanSpace_fin
  let b := c.reindex s
  let w (i : Fin n) := u (s.symm i)
  let Q : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨b.toMatrix b₀, b₀.toMatrix b, b.toMatrix_mul_toMatrix_flip b₀,
      b₀.toMatrix_mul_toMatrix_flip b⟩
  refine ⟨Q, w, fun X ↦ ?_⟩
  change b.toMatrix b₀ * D X * b₀.toMatrix b = _
  have he : (F X).toMatrix b₀ b₀ = D X := LinearMap.toMatrix_toLin b₀ b₀ _
  rw [← he, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hEig : F X (b j) = w j X • b j := by
    simpa only [b, w, Module.Basis.reindex_apply] using hcu (s.symm j) X
  rw [hEig, map_smul, Module.Basis.repr_self]
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, Ne.symm hij]

end Langlands.RealCoveringGroups

end


section

/-!
# The tangent of a closed subgroup along an ambient exponential line

The tangent factors through the closed subgroup because every defining
equation vanishes on the exponential line and has zero derivative there.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "dpt" => specOver ℝ (DualNumber ℝ)
local notation "Chart" G:arg =>
  𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicitySmooth originalRealLieSimplicityTopology originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityFinite

private abbrev realHom {T G : Grp (Over S)} (f : T ⟶ G) :
    (pt ⟶ T.X) →* (pt ⟶ G.X) :=
  ((yonedaGrp.map f).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- If the full real exponential line of an ambient tangent vector is
contained in a smooth closed algebraic subgroup, the vector is in the
image of the differential of that closed inclusion. -/
theorem mem_realDifferential_range_of_lieGroupExp_mem
    {T G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [Smooth T.X.hom]
    (f : T ⟶ G) [IsClosedImmersion f.hom.hom.left] [IsAffine T.X.left]
    (X : Tangent G)
    (hX : ∀ t : ℝ, ∃ y : pt ⟶ T.X,
      y ≫ f.hom.hom = lieGroupExp (I := Chart G) (t • X)) :
    X ∈ (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) (realHom f)).toLinearMap.range := by
  let q : dpt ⟶ G.X := (realPointTangent G.X.left (1 : pt ⟶ G.X) X).val
  have hf := (IsClosedImmersion.isAffine_surjective_of_isAffine f.hom.hom.left).2
  have hker : RingHom.ker f.hom.hom.left.appTop.hom ≤ RingHom.ker q.left.appTop.hom := by
    intro a ha
    change q.left.appTop a = 0
    apply (Scheme.ΓSpecIso (.of (DualNumber ℝ))).commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    change pointAlgHom G.X.left q a = 0
    rw [pointAlgHom_realTangent_coordinates]
    let c (t : ℝ) : pt ⟶ G.X := lieGroupExp (I := Chart G) (t • X)
    have hc : ContMDiff 𝓘(ℝ, ℝ) (Chart G) ∞ c := contMDiff_lieGroupExp_smul X
    have hc0 : c 0 = 1 := by simp [c, lieGroupExp_zero]
    have hz (t : ℝ) : realPointsEvaluation G.X.left (c t) a = 0 := by
      obtain ⟨y, hy⟩ := hX t
      change y ≫ f.hom.hom = c t at hy
      rw [← hy, realPointsEvaluation_postcomp]
      change realPointsEvaluation T.X.left y (f.hom.hom.left.appTop a) = 0
      rw [show f.hom.hom.left.appTop a = 0 from ha]
      exact map_zero (pointAlgHom T.X.left y)
    apply TrivSqZeroExt.ext
    · exact hc0 ▸ hz 0
    · let e (z : pt ⟶ G.X) := realPointsEvaluation G.X.left z a
      have he : ContMDiff (Chart G) 𝓘(ℝ, ℝ) ∞ e := contMDiff_realPointsEvaluation G.X.left a
      have hd := mfderiv_comp_apply_of_eq (0 : ℝ)
        (he.mdifferentiableAt (x := 1) (by simp)) (hc.mdifferentiableAt (by simp)) hc0 (1 : ℝ)
      have hconst : e ∘ c = fun _ : ℝ ↦ (0 : ℝ) := funext hz
      rw [hconst, mfderiv_const, zero_apply,
        show mfderiv 𝓘(ℝ, ℝ) (Chart G) c 0 (1 : ℝ) = X from mfderiv_lieGroupExp_smul_zero X] at hd
      exact hd.symm
  obtain ⟨p, hp⟩ := affine_factor_of_ker_le f.hom.hom.left hf q.left hker
  let y : dpt ⟶ T.X := Over.homMk p (by
    change p ≫ T.X.hom = (dpt).hom
    rw [← f.hom.hom.w, ← Category.assoc, hp]
    exact q.w)
  have hy : y ≫ f.hom.hom = q := Over.OverMorphism.ext hp
  let : Mono f.hom.hom := Over.mono_of_mono_left f.hom.hom
  have h₁ : points.map ℝ T.X.left (TrivSqZeroExt.fstHom ℝ ℝ ℝ) y = 1 := by
    apply (cancel_mono f.hom.hom).mp
    change (specOverHom ℝ (TrivSqZeroExt.fstHom ℝ ℝ ℝ) ≫ y) ≫ f.hom.hom =
      (1 : pt ⟶ T.X) ≫ f.hom.hom
    rw [Category.assoc, hy, MonObj.one_comp]
    exact (realPointTangent G.X.left (1 : pt ⟶ G.X) X).property
  obtain ⟨v, hv⟩ := surjective_realPointTangent_one T.X.left ⟨y, h₁⟩
  refine ⟨v, ?_⟩
  let k := f.hom.hom.left
  let : k.IsOver S := ⟨f.hom.hom.w⟩
  let : IsMonHom (k.asOver S) := by
    change IsMonHom f.hom.hom
    infer_instance
  have hn := realPointTangent_natural T.X.left k (1 : pt ⟶ T.X) v
  have hone : realPointsMap k (1 : pt ⟶ T.X) = 1 := (realPointsMap k).map_one
  rw [hone] at hn
  apply injective_realPointTangent_one G.X.left
  apply Subtype.ext
  exact hn.trans ((congrArg (fun z ↦ z.val ≫ f.hom.hom) hv).trans hy)

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open LieAlgebra LieModule
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicitySmooth originalRealLieSimplicityTopology originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityFinite originalRealLieSimplicityAlgClosure

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- A closed split torus whose real Lie algebra is self-centralizing
in the ambient real Lie algebra is geometrically maximal. -/
private theorem isGeometricMaximalTorus_of_selfCentralizing_realDifferential
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S)))
    (hcent :
      let T := (P : Grp (Over S))
      letI : IsClosedImmersion P.arrow.hom.hom.left := hP
      letI : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
      letI : Smooth T.X.hom := hT.smooth
      let i : (pt ⟶ T.X) →* (pt ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
      let d := LieGroups.homLieDifferential (I := Chart T) (J := Chart G) i
      ∀ X : Tangent G, X ∈ d.toLinearMap.range ↔ ∀ v, ⁅d v, X⁆ = 0) :
    IsGeometricMaximalTorus ℝ ℂ G P := by
  classical
  let T := (P : Grp (Over S))
  let k := P.arrow.hom.hom.left
  let : IsClosedImmersion k := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom k
  let : Smooth T.X.hom := hT.smooth
  let : k.IsOver S := ⟨P.arrow.hom.hom.w⟩
  let : IsMonHom (k.asOver S) := by
    change IsMonHom P.arrow.hom.hom
    infer_instance
  let : IsAlgebraicGroup G.X.left S := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let i : (pt ⟶ T.X) →* (pt ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
  let d := LieGroups.homLieDifferential (I := Chart T) (J := Chart G) i
  have hi : ContMDiff (Chart T) (Chart G) ∞ i := contMDiff_realPointsMap T.X.left k
  let a := (LieGroups.homLieHom i hi).range
  have hA := torusDifferential_range_isCartanSubalgebra_and_isTriangularizable_of_zero_weight
    G.X.left T.X.left k hT hcent
  change a.IsCartanSubalgebra ∧ IsTriangularizable ℝ a (Tangent G) at hA
  let : a.IsCartanSubalgebra := hA.1
  let : IsTriangularizable ℝ a (Tangent G) := hA.2
  have hf (α : a.root) : ∃ x : a, (α.1 : a →ₗ[ℝ] ℝ) x ≠ 0 := by
    by_contra! hz
    exact a.isNonZero_coe_root α (funext hz)
  obtain ⟨H, hH⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun α : a.root ↦ (α.1 : a →ₗ[ℝ] ℝ)) hf
  have hc := algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots
    P hP hT a (by rfl) H hH
  obtain ⟨v, hv⟩ : (H : Tangent G) ∈ d.toLinearMap.range := H.property
  let s : pt ⟶ T.X := lieGroupExp (I := Chart T) v
  have hs : s ≫ P.arrow.hom.hom = lieGroupExp (I := Chart G) (H : Tangent G) := by
    change i (lieGroupExp (I := Chart T) v) = _
    rw [lieGroupExp_naturality i hi]
    change lieGroupExp (I := Chart G) (d v) = _
    exact congrArg (fun x : Tangent G ↦ lieGroupExp (I := Chart G) x) hv
  exact isGeometricMaximalTorus_of_eq_algebraicRealPointCentralizer G P hP hT s (hs.symm ▸ hc)

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj TensorProduct ContDiff Manifold Matrix Matrix.Norms.Operator BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup originalRealLieSimplicityT2
  originalRealLieSimplicityRegularity originalRealLieSimplicityFinite
  originalRealLieSimplicityAlgClosure

attribute [local instance] matrixRepresentationPointTopology matrixRepresentationPointT2
  matrixRepresentationPointChart matrixRepresentationPointLieGroup matrixRepresentationComplete

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- If the Cartan involution negates the actual intersection of the
Borel Lie algebra and its transform, the intersection is the differential
image of a closed split torus contained in both original Borels. -/
theorem exists_splitTorus_of_negated_borelIntersection
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    letI : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
    letI : IsAffine (B : Grp (Over S)).X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    letI : Smooth (B : Grp (Over S)).X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
    ∀ (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
      let j : (pt ⟶ (B : Grp (Over S)).X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
      let b := (LieGroups.homLieHom j (contMDiff_borelGroupHom_realPoints B.arrow)).range
      let τ := mulAutDifferential θ hs hi
      let a := b ⊓ b.comap τ.toLieHom
      (∀ X : a, τ (X : Tangent G) = -(X : Tangent G)) →
      ∃ T : Subobject G, ∃ hclosed : IsClosedSubgroupScheme G T,
        ∃ hsplit : IsSplitTorus ℝ (T : Grp (Over S)),
          letI : IsClosedImmersion T.arrow.hom.hom.left := hclosed
          letI : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
          letI : Smooth (T : Grp (Over S)).X.hom := hsplit.smooth
          let i : (pt ⟶ (T : Grp (Over S)).X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
          T ≤ B ⊓ (Subobject.pullback ϑ).obj B ∧
            (LieGroups.homLieHom i (contMDiff_borelGroupHom_realPoints T.arrow)).range = a := by
  intro hs hi j b τ a hneg
  let C := (B : Grp (Over S))
  let : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth C.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let I := Chart G
  let J := B ⊓ (Subobject.pullback ϑ).obj B
  let A := (J : Grp (Over S))
  let hj := contMDiff_borelGroupHom_realPoints B.arrow
  let : IsSolvable (Tangent C) := isSolvable_realLie_of_geometricBorel G B hB
  let : IsSolvable b := inferInstanceAs (IsSolvable (LieGroups.homLieHom j hj).range)
  obtain ⟨n, f, hf, hRθ⟩ := exists_algebraic_cartanMatrix_closedImmersion G ϑ hϑ θ hreal hc
  let M := Matrix (Fin n) (Fin n) ℝ
  let : IsClosedImmersion f.hom.hom.left := hf
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let R := generalLinearRealPointHom G.X.left n f
  have hRi := injective_generalLinearRealPointHom G.X.left n f
  have hR : ContMDiff I 𝓘(ℝ, M) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R
      (continuous_generalLinearRealPointHom G.X.left n f)
  let e := LieGroups.unitsLieAlgebraEquiv (A := M)
  let ρ := e.toLieHom.comp (LieGroups.homLieHom R hR)
  have hθinv : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ,
      Grp.id_hom_hom, Category.comp_id]
  have hτ : Function.Involutive τ := mfderiv_one_involutive θ hs hθinv
  have hρτ (X : Tangent G) : ρ (τ X) = -(ρ X)ᵀ :=
    matrixLieDifferential_neg_transpose θ hs R hR hRθ X
  have : Finite R.ker := by rw [R.ker_eq_bot_iff.mpr hRi]; infer_instance
  have hρ : Function.Injective ρ := e.injective.comp (injective_mfderiv_of_finite_ker R hR)
  let : IsLieAbelian a := isLieAbelian_inf_comap_of_negativeTranspose τ hτ ρ hρ hρτ b
  let D := (ρ.comp a.incl).toLinearMap
  obtain ⟨Q, w, hw⟩ := exists_diagonal_conjugation_of_commuting_symmetric_family D
    (fun X ↦ by
      change (ρ (X : Tangent G))ᵀ = ρ (X : Tangent G)
      have h := hρτ X
      rw [hneg X, map_neg, neg_inj] at h
      exact h.symm)
    (fun X Y ↦ by
      apply commute_iff_lie_eq.mpr
      change ⁅ρ (X : Tangent G), ρ (Y : Tangent G)⁆ = 0
      rw [← ρ.map_lie, show ⁅(X : Tangent G), (Y : Tangent G)⁆ = 0 from
        congrArg (fun Z : a ↦ (Z : Tangent G)) (trivial_lie_zero a a X Y), map_zero])
  let L := GeneralLinear.groupScheme ℝ n
  let u : (pt ⟶ L.X) ≃* Mˣ := GeneralLinear.schemePointsMulEquiv n ℝ
  let q : points ℝ L.X.left ℝ := u.symm Q
  let κ : L ≅ L := conjugationIsoByRealPoint L.X.left q
  let f' := f ≫ κ.hom
  let : IsIso κ.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over S)) ⋙ Over.forget S).map κ.hom))
  let : IsClosedImmersion f'.hom.hom.left := by
    change IsClosedImmersion (f.hom.hom.left ≫ κ.hom.hom.hom.left)
    infer_instance
  let : IsClosedImmersion J.arrow.hom.hom.left :=
    isClosedSubgroupScheme_inf G B ((Subobject.pullback ϑ).obj B)
      (isClosedSubgroupScheme_of_geometricBorel G B hB)
      (isClosedSubgroupScheme_pullback G B ϑ (isClosedSubgroupScheme_of_geometricBorel G B hB))
  let i := J.arrow ≫ f'
  let : IsClosedImmersion i.hom.hom.left := by
    change IsClosedImmersion (J.arrow.hom.hom.left ≫ f'.hom.hom.left)
    infer_instance
  have hmem (X : a) : lieGroupExp (I := I) (X : Tangent G) ∈ subgroupSchemePoints G J pt := by
    simpa only [one_smul] using lieGroupExp_mem_borel_intersection_of_mem_differential_inf
      G B ϑ θ hreal hs hi hj X X.property 1
  choose g hg using fun X : a ↦ (mem_subgroupSchemePoints_iff G J pt _).mp (hmem X)
  have hconj (z : pt ⟶ G.X) :
      u (z ≫ f'.hom.hom) = Q * R z * Q⁻¹ := by
    have hz : z ≫ f'.hom.hom = (z ≫ f.hom.hom) ≫ conjugationByRealPoint L.X.left q := by
      simp only [f', Grp.comp_hom_hom, Category.assoc]
      rfl
    have hp : u q = Q := u.apply_symm_apply Q
    have hq : (z ≫ f.hom.hom) ≫ conjugationByRealPoint L.X.left q =
        MulAut.conj q (z ≫ f.hom.hom) :=
      realPoint_comp_conjugationByRealPoint L.X.left q (z ≫ f.hom.hom)
    calc
      _ = u (MulAut.conj q (z ≫ f.hom.hom)) := congrArg u (hz.trans hq)
      _ = _ := by
        change u (MulAut.conj q (z ≫ f.hom.hom)) = Q * u (z ≫ f.hom.hom) * Q⁻¹
        simp only [MulAut.conj_apply, map_mul, map_inv, hp]
  have hdiag (X : a) : (u (g X ≫ i.hom.hom) : M) =
      Matrix.diagonal (fun k ↦ Real.exp (w k X)) := by
    have hgi : g X ≫ i.hom.hom = lieGroupExp (I := I) (X : Tangent G) ≫ f'.hom.hom := by
      simp only [i, Grp.comp_hom_hom, ← Category.assoc, hg X]
    rw [hgi, hconj, Units.val_mul, Units.val_mul, lieGroupExp_naturality R hR,
      units_val_lieGroupExp]
    change (Q : M) * NormedSpace.exp (D X) * (↑(Q⁻¹) : M) = _
    rw [← NormedSpace.exp_units_conj, hw, Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]
  obtain ⟨T₀, k, p, hsplit₀, hk, hp, _⟩ :=
    exists_closedSplitTorus_of_real_diagonalExponential_family A i w g hdiag
  let : IsClosedImmersion k.hom.hom.left := hk
  let l := k ≫ J.arrow
  let : IsClosedImmersion l.hom.hom.left := by
    change IsClosedImmersion (k.hom.hom.left ≫ J.arrow.hom.hom.left)
    infer_instance
  let : Mono l := (Grp.forget (Over S) ⋙ Over.forget S).mono_of_mono_map
    (show Mono l.hom.hom.left from inferInstance)
  let T := Subobject.mk l
  let ξ := Subobject.underlyingIso l
  have hξ : ξ.inv ≫ T.arrow = l := Subobject.underlyingIso_arrow l
  have he : ξ.hom ≫ l = T.arrow :=
    (congrArg (fun j ↦ ξ.hom ≫ j) hξ.symm).trans (Iso.hom_inv_id_assoc ξ T.arrow)
  have hclosed : IsClosedSubgroupScheme G T := by
    have : IsIso ξ.hom.hom.hom.left := inferInstanceAs
      (IsIso (((Grp.forget (Over S)) ⋙ Over.forget S).map ξ.hom))
    have h : IsClosedImmersion (ξ.hom ≫ l).hom.hom.left := by
      change IsClosedImmersion (ξ.hom.hom.hom.left ≫ l.hom.hom.left)
      infer_instance
    change IsClosedImmersion T.arrow.hom.hom.left
    exact Eq.mp (congrArg (fun j ↦ IsClosedImmersion j.hom.hom.left) he) h
  have hsplit : IsSplitTorus ℝ (T : Grp (Over S)) := IsSplitTorus.of_iso ℝ ξ hsplit₀
  let : IsClosedImmersion T.arrow.hom.hom.left := hclosed
  let : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth (T : Grp (Over S)).X.hom := hsplit.smooth
  have hTJ : T ≤ J := by
    apply Subobject.le_of_comm (ξ.hom ≫ k)
    exact (Category.assoc ξ.hom k J.arrow).trans he
  refine ⟨T, hclosed, hsplit, hTJ, le_antisymm ?_ ?_⟩
  · rintro X ⟨Z, rfl⟩
    -- Factor the torus inclusion through each Borel and differentiate.
    have hTB : T ≤ B := hTJ.trans inf_le_left
    have hTθB : T ≤ (Subobject.pullback ϑ).obj B := hTJ.trans inf_le_right
    let r₁ := Subobject.ofLE T B hTB
    let r₂ := Subobject.ofLE T ((Subobject.pullback ϑ).obj B) hTθB ≫ Subobject.pullbackπ ϑ B
    have h₁ : r₁ ≫ B.arrow = T.arrow := Subobject.ofLE_arrow hTB
    have h₂ : r₂ ≫ B.arrow = T.arrow ≫ ϑ := by
      dsimp only [r₂]
      rw [Category.assoc, (Subobject.isPullback ϑ B).w, ← Category.assoc, Subobject.ofLE_arrow]
    let rmap {U V : Grp (Over S)} (r : U ⟶ V) :
        (pt ⟶ U.X) →* (pt ⟶ V.X) := ((yonedaGrp.map r).app (op pt)).hom
    have hj₁ : (rmap B.arrow).comp (rmap r₁) = rmap T.arrow := by
      apply MonoidHom.ext
      intro x
      change (x ≫ r₁.hom.hom) ≫ B.arrow.hom.hom = x ≫ T.arrow.hom.hom
      rw [Category.assoc, ← Grp.comp_hom_hom, h₁]
    have hj₂ : (rmap B.arrow).comp (rmap r₂) = θ.toMonoidHom.comp (rmap T.arrow) := by
      apply MonoidHom.ext
      intro x
      change (x ≫ r₂.hom.hom) ≫ B.arrow.hom.hom = θ (x ≫ T.arrow.hom.hom)
      rw [hreal, Category.assoc, ← Grp.comp_hom_hom, h₂, Grp.comp_hom_hom, Category.assoc]
    have hd₁ := LieGroups.homLieDifferential_comp (rmap r₁) (rmap B.arrow)
      (contMDiff_borelGroupHom_realPoints r₁) hj
    have hd₂ := LieGroups.homLieDifferential_comp (rmap r₂) (rmap B.arrow)
      (contMDiff_borelGroupHom_realPoints r₂) hj
    have hd₃ := LieGroups.homLieDifferential_comp (rmap T.arrow) θ.toMonoidHom
      (contMDiff_borelGroupHom_realPoints T.arrow) hs
    rw [hj₁] at hd₁
    rw [hj₂] at hd₂
    exact ⟨⟨LieGroups.homLieHom (rmap r₁) (contMDiff_borelGroupHom_realPoints r₁) Z,
        (congrArg (fun d ↦ d Z) hd₁).symm⟩,
      ⟨LieGroups.homLieHom (rmap r₂) (contMDiff_borelGroupHom_realPoints r₂) Z,
        (congrArg (fun d ↦ d Z) (hd₃.symm.trans hd₂)).symm⟩⟩
  · intro X hX
    apply mem_realDifferential_range_of_lieGroupExp_mem T.arrow X
    intro t
    let Y : a := t • ⟨X, hX⟩
    refine ⟨p Y ≫ ξ.inv.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, hξ, show l = k ≫ J.arrow from rfl,
      Grp.comp_hom_hom, ← Category.assoc, hp Y, hg Y]
    rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Negation and self-centralization of the actual real Borel intersection
give the compatible geometrically maximal torus of the original group. -/
theorem exists_stable_splitMaximalTorus_of_borelIntersection
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    letI : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
    letI : IsAffine (B : Grp (Over S)).X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    letI : Smooth (B : Grp (Over S)).X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
    ∀ (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
      let j : (pt ⟶ (B : Grp (Over S)).X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
      let b := (LieGroups.homLieHom j (contMDiff_borelGroupHom_realPoints B.arrow)).range
      let τ := mulAutDifferential θ hs hi
      let a := b ⊓ b.comap τ.toLieHom
      (∀ X : a, τ (X : Tangent G) = -(X : Tangent G)) →
      (∀ X : Tangent G, X ∈ a ↔ ∀ Y : a, ⁅(Y : Tangent G), X⁆ = 0) →
      ∃ T : Subobject G, IsGeometricMaximalTorus ℝ ℂ G T ∧
        IsSplitTorus ℝ (T : Grp (Over S)) ∧ T ≤ B ∧
        ∀ x ∈ subgroupSchemePoints G T pt, θ x ∈ subgroupSchemePoints G T pt := by
  intro hs hi j b τ a hneg hcent
  obtain ⟨T, hclosed, hsplit, hTJ, hLie⟩ :=
    exists_splitTorus_of_negated_borelIntersection G B hB ϑ hϑ θ hreal hc hs hi hneg
  let C := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hclosed
  let : IsAffine C.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth C.X.hom := hsplit.smooth
  let i : (pt ⟶ C.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  let d := LieGroups.homLieDifferential (I := Chart C) (J := Chart G) i
  have hLie' : d.toLinearMap.range = a.toSubmodule :=
    congrArg LieSubalgebra.toSubmodule hLie
  have hd (X : Tangent G) : X ∈ d.toLinearMap.range ↔ ∀ v, ⁅d v, X⁆ = 0 := by
    constructor
    · intro hx v
      have hXa : X ∈ a := by
        change X ∈ a.toSubmodule
        rwa [← hLie']
      have hva : d v ∈ a := by
        change d v ∈ a.toSubmodule
        rw [← hLie']
        exact ⟨v, rfl⟩
      exact (hcent X).mp hXa ⟨d v, hva⟩
    · intro hx
      rw [hLie']
      apply (hcent X).mpr
      intro Y
      obtain ⟨v, hv⟩ : (Y : Tangent G) ∈ d.toLinearMap.range := hLie'.symm ▸ Y.property
      exact hv ▸ hx v
  refine ⟨T, isGeometricMaximalTorus_of_selfCentralizing_realDifferential T hclosed hsplit hd,
    hsplit, hTJ.trans inf_le_left, ?_⟩
  exact stable_splitTorus_of_le_geometricBorel_and_pullback G B hB ϑ hϑ θ hreal hc
    T hclosed hsplit (hTJ.trans inf_le_left) (hTJ.trans inf_le_right)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Negation and self-centralization for a prescribed Borel are obtained from
the split Cartan comparison using the nondegenerate Killing form. -/
theorem exists_stable_splitMaximalTorus_of_splitBorelComparison_of_isKilling
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (a₀ : LieSubalgebra ℝ (Tangent G)) [a₀.IsCartanSubalgebra] [IsTriangularizable ℝ a₀ (Tangent G)]
    (H : a₀) (hreg : ∀ α : a₀.root, α.1 H ≠ 0)
    (b₀ : LieSubalgebra ℝ (Tangent G))
    (h₀ : b₀.toSubmodule = a₀.toSubmodule ⊔
      ⨆ α : {α : a₀.root // 0 < α.1.1 H}, (rootSpace a₀ (α.1.1 : a₀ → ℝ)).toSubmodule)
    (e : (ℂ ⊗[ℝ] Tangent G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Tangent G)) :
    letI : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
    letI : IsAffine (B : Grp (Over S)).X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    letI : Smooth (B : Grp (Over S)).X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
    let j : (pt ⟶ (B : Grp (Over S)).X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
    let b := (LieGroups.homLieHom j (contMDiff_borelGroupHom_realPoints B.arrow)).range
    (complexifiedLieSubalgebra b).toSubmodule =
      (complexifiedLieSubalgebra b₀).toSubmodule.map e.toLinearMap →
    ∃ T : Subobject G, IsGeometricMaximalTorus ℝ ℂ G T ∧
      IsSplitTorus ℝ (T : Grp (Over S)) ∧ T ≤ B ∧
      ∀ x ∈ subgroupSchemePoints G T pt, θ x ∈ subgroupSchemePoints G T pt := by
  let C := (B : Grp (Over S))
  let : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth C.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  let : GeometricallyConnected (G.X.left ↘ S) := ‹GeometricallyConnected G.X.hom›
  intro j b hcomp
  let : IsSolvable (Tangent C) := isSolvable_realLie_of_geometricBorel G B hB
  let : IsSolvable b := (LieGroups.homLieHom j (contMDiff_borelGroupHom_realPoints B.arrow)).isSolvable_range
  obtain ⟨hs, hi, hab⟩ :=
    exists_cartanDifferential_solvable_intersection_isLieAbelian G ϑ hϑ θ hreal hc
  let τ := mulAutDifferential θ hs hi
  let : IsLieAbelian ↥(b ⊓ b.comap τ.toLieHom) := hab b
  obtain ⟨d, hd, hinv, hpos, hrad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hreal hc
  let := hrad
  have heq : d = τ := LieEquiv.ext hd
  have hτinv : Function.Involutive τ := by
    apply mfderiv_one_involutive θ hs
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hτ : IsCartanInvolution τ :=
    isCartanInvolution_of_posDef_derived τ hτinv (by rwa [← heq])
  obtain ⟨hneg, hcent⟩ :=
    negation_and_selfCentralization_of_splitBorelComparison τ hτ b a₀ H hreg b₀ h₀ e hcomp
  apply exists_stable_splitMaximalTorus_of_borelIntersection G B hB ϑ hϑ θ hreal hc hs hi
  · intro x
    exact hneg x x.property
  · intro x
    refine ⟨?_, hcent x⟩
    intro hx y
    exact congrArg Subtype.val (trivial_lie_zero _ _ y ⟨x, hx⟩)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The original geometric Borel contains a compatible split maximal
torus when its complexified Lie algebra is conjugate to the
nonnegative root spaces of an original split Cartan. -/
theorem exists_stable_splitMaximalTorus_of_splitBorelComparison
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G)
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (a₀ : LieSubalgebra ℝ (Tangent G)) [a₀.IsCartanSubalgebra] [IsTriangularizable ℝ a₀ (Tangent G)]
    (H : a₀) (hreg : ∀ α : a₀.root, α.1 H ≠ 0)
    (b₀ : LieSubalgebra ℝ (Tangent G))
    (h₀ : b₀.toSubmodule = a₀.toSubmodule ⊔
      ⨆ α : {α : a₀.root // 0 < α.1.1 H}, (rootSpace a₀ (α.1.1 : a₀ → ℝ)).toSubmodule)
    (e : (ℂ ⊗[ℝ] Tangent G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Tangent G)) :
    letI : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
    letI : IsAffine (B : Grp (Over S)).X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    letI : Smooth (B : Grp (Over S)).X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
    let j : (pt ⟶ (B : Grp (Over S)).X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
    let b := (LieGroups.homLieHom j (contMDiff_borelGroupHom_realPoints B.arrow)).range
    (complexifiedLieSubalgebra b).toSubmodule =
      (complexifiedLieSubalgebra b₀).toSubmodule.map e.toLinearMap →
    ∃ T : Subobject G, IsGeometricMaximalTorus ℝ ℂ G T ∧
      IsSplitTorus ℝ (T : Grp (Over S)) ∧ T ≤ B ∧
      ∀ x ∈ subgroupSchemePoints G T pt, θ x ∈ subgroupSchemePoints G T pt := by
  let : GeometricallyConnected (G.X.left ↘ S) := ‹GeometricallyConnected G.X.hom›
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  let : IsSimple ℝ (Tangent G) :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hG ϑ hϑ θ hreal hc
  exact exists_stable_splitMaximalTorus_of_splitBorelComparison_of_isKilling
    G B hB ϑ hϑ θ hreal hc a₀ H hreg b₀ h₀ e


end Langlands.RealCoveringGroups

end
end

