import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricMaximalityFromCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Geometric maximality from a real Lie centralizer

The differential image of a split torus is a split Cartan subalgebra if it
equals its Lie centralizer. A regular split Cartan exponential then has
the original split torus as its algebraic centralizer.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open LieAlgebra LieModule
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

private abbrev splitCartanTorusRealMap {A G : Grp (Over S)} (f : A ⟶ G) :
    (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
/-- A closed split torus whose differential has image a split Cartan
subalgebra is geometrically maximal.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem isGeometricMaximalTorus_of_splitCartan_differential
    [IsAlgClosure ℝ ℂ] {G : Grp (Over S)}
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S))) :
    let T := (P : Grp (Over S))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
        (splitCartanTorusRealMap P.arrow)).toLinearMap.range = a.toSubmodule →
      IsGeometricMaximalTorus ℝ ℂ G P := by
  dsimp only
  let T := (P : Grp (Over S))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  intro a _ _ ha
  have hroot (i : a.root) : ∃ x : a, (i.1 : a →ₗ[ℝ] ℝ) x ≠ 0 := by
    by_contra! hz
    exact a.isNonZero_coe_root i (funext hz)
  obtain ⟨H, hreg⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : a.root ↦ (i.1 : a →ₗ[ℝ] ℝ)) hroot
  have hcen := algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots
    P hP hT a ha H hreg
  have hmem : (H : Tangent G) ∈ (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
      (splitCartanTorusRealMap P.arrow)).toLinearMap.range := ha.symm ▸ H.property
  obtain ⟨v, hv⟩ := hmem
  let s : pt ⟶ T.X := lieGroupExp (I := Chart T) v
  let j := P.arrow.hom.hom.left
  let : j.IsOver S := ⟨Over.w P.arrow.hom.hom⟩
  let : IsMonHom (j.asOver S) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
  have hj : ContMDiff (Chart T) (Chart G) ∞ (splitCartanTorusRealMap P.arrow) :=
    contMDiff_realPointsMap T.X.left j
  have hnat := lieGroupExp_naturality (I := Chart T) (J := Chart G)
    (splitCartanTorusRealMap P.arrow) hj v
  change s ≫ P.arrow.hom.hom =
    lieGroupExp (I := Chart G) ((LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
      (splitCartanTorusRealMap P.arrow)).toLinearMap v) at hnat
  rw [hv] at hnat
  apply isGeometricMaximalTorus_of_eq_algebraicRealPointCentralizer G P hP hT s
  rw [hnat]
  exact hcen

section SelfCentralizer

attribute [local instance] adjointWeightPointTopology adjointWeightPointChart
  adjointWeightPointLieGroup adjointWeightAmbientAffine adjointWeightAmbientT2

set_option backward.isDefEq.respectTransparency false in
/-- A closed split torus with self-centralizing differential image is
geometrically maximal.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem isGeometricMaximalTorus_of_selfCentralizing_realDifferential
    [IsAlgClosure ℝ ℂ] {G : Grp (Over S)}
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S))) :
    let T := (P : Grp (Over S))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let d := LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
      (splitCartanTorusRealMap P.arrow)
    (∀ X : Tangent G, X ∈ d.toLinearMap.range ↔ ∀ v, ⁅d v, X⁆ = 0) →
      IsGeometricMaximalTorus ℝ ℂ G P := by
  dsimp only
  let T := (P : Grp (Over S))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  let : IsAlgebraicGroup G.X.left S :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  intro hz
  let j := P.arrow.hom.hom.left
  let : j.IsOver S := ⟨Over.w P.arrow.hom.hom⟩
  let : IsMonHom (j.asOver S) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
  let d := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T.X.left j)
  have hT' : IsSplitTorus ℝ (Grp.mk (T.X.left.asOver S)) := hT
  obtain ⟨hCartan, hsplit⟩ :=
    torusDifferential_range_isCartanSubalgebra_and_isTriangularizable_of_zero_weight
      G.X.left T.X.left j hT' hz
  let : d.range.IsCartanSubalgebra := hCartan
  let : IsTriangularizable ℝ d.range (Tangent G) := hsplit
  exact isGeometricMaximalTorus_of_splitCartan_differential P hP hT d.range rfl

end SelfCentralizer

set_option backward.isDefEq.respectTransparency false in
/-- A split torus is geometrically maximal if its differential image is
an abelian Lie subalgebra equal to the Lie centralizer of one of its elements. -/
theorem isGeometricMaximalTorus_of_differential_eq_lieCentralizer
    [IsAlgClosure ℝ ℂ] {G : Grp (Over S)}
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S))) :
    let T := (P : Grp (Over S))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [IsLieAbelian a],
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
        (splitCartanTorusRealMap P.arrow)).toLinearMap.range = a.toSubmodule →
      ∀ H : a, LinearMap.ker (ad ℝ (Tangent G) (H : Tangent G)) = a.toSubmodule →
        IsGeometricMaximalTorus ℝ ℂ G P := by
  dsimp only
  let T := (P : Grp (Over S))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  intro a _ ha H hH
  let d := LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
    (splitCartanTorusRealMap P.arrow)
  have hm (X : Tangent G) : X ∈ d.toLinearMap.range ↔ X ∈ a := by
    rw [ha]
    rfl
  have hz (X : Tangent G) : X ∈ d.toLinearMap.range ↔ ∀ v, ⁅d v, X⁆ = 0 := by
    constructor
    · intro hX v
      have hV : d v ∈ a := (hm _).mp ⟨v, rfl⟩
      exact congrArg Subtype.val
        (LieModule.IsTrivial.trivial (⟨d v, hV⟩ : a) (⟨X, (hm X).mp hX⟩ : a))
    · intro hX
      obtain ⟨v, hv⟩ := (hm _).mpr H.property
      have hker : X ∈ LinearMap.ker (ad ℝ (Tangent G) (H : Tangent G)) := by
        change ⁅(H : Tangent G), X⁆ = 0
        rw [← hv]
        exact hX v
      rw [hH] at hker
      exact (hm X).mpr hker
  exact isGeometricMaximalTorus_of_selfCentralizing_realDifferential P hP hT hz

end Langlands.RealCoveringGroups
