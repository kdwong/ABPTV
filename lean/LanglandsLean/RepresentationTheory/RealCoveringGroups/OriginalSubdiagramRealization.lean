import LanglandsLean.RepresentationTheory.RealCoveringGroups.Proposition81Reduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleFactorBorelNormalization

/-! # Split based realizations of the prescribed connected subdiagrams -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.RootData Langlands.Tori
open LieAlgebra IsKilling LieGroups LieModule
open scoped CategoryTheory.MonObj Classical ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "RP" G:arg => (pt ⟶ Grp.X G)
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

attribute [local instance] originalComponentIsogenyOver originalComponentIsogenyGrp
  originalComponentIsogenyTopology originalComponentIsogenySmooth originalComponentIsogenyConnected
  originalComponentIsogenyAlgebraicGroup originalComponentIsogenyCharts originalComponentIsogenyLieGroup
  originalComponentIsogenyT2 originalComponentIsogenyRegularity originalComponentIsogenyTopologicalGroup
  leviFactorTangentFiniteDimensional

/-- A split based group together with its specified split torus,
positive Borel, and compatible real Cartan involution.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
structure OriginalBasedSplitGroup (G : Grp (Over S))
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)] where
  torus : Subobject G
  borel : Subobject G
  involution : MulAut (RP G)
  cartan : LieSubalgebra ℝ (Tangent G)
  isCartan : cartan.IsCartanSubalgebra
  triangularizable : IsTriangularizable ℝ cartan (Tangent G)
  base :
    letI := isCartan
    letI := triangularizable
    (rootSystem cartan).Base
  direction : cartan
  directionPositive :
    letI := isCartan
    letI := triangularizable
    ∀ α : base.support, 0 < α.val.val direction
  borelDatum :
    letI := isCartan
    OriginalSimpleFactorBorelDatum G torus borel involution cartan direction

/-- The based split geometries of a fixed family of simple groups.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
structure OriginalBasedSplitGroupFamily {J : Type*} (G : J → Grp (Over S)) where
  affine : ∀ j, IsAffine (G j).X.left
  smooth : ∀ j, Smooth (G j).X.hom
  geometricallyConnected : ∀ j, GeometricallyConnected (G j).X.hom
  killing :
    letI := affine
    letI := smooth
    ∀ j, IsKilling ℝ (Tangent (G j))
  simple :
    letI := affine
    letI := smooth
    ∀ j, IsSimple ℝ (Tangent (G j))
  based :
    letI := affine
    letI := smooth
    letI := geometricallyConnected
    letI := killing
    ∀ j, OriginalBasedSplitGroup (G j)

set_option maxHeartbeats 2000000 in
/-- The prescribed algebraically simply connected split groups of
the nonempty connected subdiagrams of a based root system.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
structure OriginalSubdiagramRealization
    {I M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {P : RootPairing I ℝ M N} (Δ : P.Base)
    (G : ConnectedDynkinSubdiagram Δ → Grp (Over S)) where
  geometry : OriginalBasedSplitGroupFamily G
  connected : ∀ E, ConnectedSpace (RP (G E))
  simplyConnected : ∀ E,
    letI := geometry.affine E
    letI := geometry.smooth E
    letI := geometry.geometricallyConnected E
    IsAlgebraicallySimplyConnected ℝ (G E).X.left
  vertices :
    letI := geometry.affine
    letI := geometry.smooth
    letI := geometry.geometricallyConnected
    letI := geometry.killing
    ∀ E : ConnectedDynkinSubdiagram Δ, ↥E.val ≃ (geometry.based E).base.support
  pairing :
    letI := geometry.affine
    letI := geometry.smooth
    letI := geometry.geometricallyConnected
    letI := geometry.killing
    ∀ (E : ConnectedDynkinSubdiagram Δ) (x y : ↥E.val),
      let g := geometry.based E
      letI := g.isCartan
      letI := g.triangularizable
      (rootSystem g.cartan).pairing (vertices E x) (vertices E y) = P.pairing x.val.val y.val.val

/-- The scaled Cartan pairings of two based split groups agree under the
given equivalence of their simple roots. The multiplier is computed in
the first root system.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
abbrev OriginalBasedSplitGroup.HasAssociatedPairing
    {G Gℓ : Grp (Over S)}
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsAffine Gℓ.X.left] [Smooth Gℓ.X.hom] [GeometricallyConnected Gℓ.X.hom]
    [IsKilling ℝ (Tangent G)] [IsKilling ℝ (Tangent Gℓ)]
    (g : OriginalBasedSplitGroup G) (gℓ : OriginalBasedSplitGroup Gℓ)
    (e : g.base.support ≃ gℓ.base.support) : Prop :=
  letI := g.isCartan
  letI := g.triangularizable
  letI := gℓ.isCartan
  letI := gℓ.triangularizable
  let q (z : g.base.support) : ℝ :=
    if (rootSystem g.cartan).IsG2 ∨ ∀ β,
      ((rootSystem g.cartan).posRootForm ℤ).rootLength β ≤
        ((rootSystem g.cartan).posRootForm ℤ).rootLength z then 2 else 1
  ∀ x y, q x * (rootSystem gℓ.cartan).pairing (e x) (e y) =
    q y * (rootSystem g.cartan).pairing x y

set_option maxHeartbeats 2000000 in
/-- The reference groups realize the based associated pairings of
the prescribed original simple-group family. The multiplier is
computed in each original simple root system.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
structure OriginalAssociatedSubdiagramRealization
    {I M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {P : RootPairing I ℝ M N} {Δ : P.Base}
    {G : ConnectedDynkinSubdiagram Δ → Grp (Over S)}
    (original : OriginalSubdiagramRealization Δ G)
    (Gℓ : ConnectedDynkinSubdiagram Δ → Grp (Over S)) where
  geometry : OriginalBasedSplitGroupFamily Gℓ
  vertices :
    letI := original.geometry.affine
    letI := original.geometry.smooth
    letI := original.geometry.geometricallyConnected
    letI := original.geometry.killing
    letI := geometry.affine
    letI := geometry.smooth
    letI := geometry.geometricallyConnected
    letI := geometry.killing
    ∀ E, (original.geometry.based E).base.support ≃ (geometry.based E).base.support
  pairing :
    letI := original.geometry.affine
    letI := original.geometry.smooth
    letI := original.geometry.geometricallyConnected
    letI := original.geometry.killing
    letI := geometry.affine
    letI := geometry.smooth
    letI := geometry.geometricallyConnected
    letI := geometry.killing
    ∀ E, (original.geometry.based E).HasAssociatedPairing (geometry.based E) (vertices E)

end Langlands.RealCoveringGroups
