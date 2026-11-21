import LanglandsLean.AlgebraicGeometry.HopfCotangent
import LanglandsLean.AlgebraicGroups.ReductiveGroups.UnipotentRadical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Étaleness from the real differential

The differential on the original real points determines precomposition
on derivations at the identity of the coordinate Hopf algebras.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.LinearAlgebraicGroups
open scoped Manifold

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ

variable {G H : Scheme} [G.Over (Spec RR)] [H.Over (Spec RR)]
  [GrpObj (G.asOver (Spec RR))] [GrpObj (H.asOver (Spec RR))] [IsAffine G] [IsAffine H]

local instance coordinateHopf (X : Scheme) [X.Over (Spec RR)] [GrpObj (X.asOver (Spec RR))]
    [IsAffine X] : HopfAlgebra ℝ Γ(X, ⊤) :=
  AlgebraicGeometry.instHopfAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfGrpObjOverSchemeSpecAsOverOfIsAffine
    (R := RR) (G := X)

local instance coordinatePointsTopology (X : Scheme) [X.Over (Spec RR)]
    [GrpObj (X.asOver (Spec RR))] :
    TopologicalSpace (points ℝ X ℝ) :=
  realPointsTopology X

local instance coordinatePointsCharts (X : Scheme) [X.Over (Spec RR)]
    [GrpObj (X.asOver (Spec RR))] [IsAffine X] [Smooth (X ↘ Spec RR)] :
    ChartedSpace (Fin (realPointsDimension X) → ℝ) (points ℝ X ℝ) :=
  realPointsChartedSpace X

set_option backward.isDefEq.respectTransparency false in
private theorem exists_coordinateBialgHom (f : G ⟶ H) [f.IsOver (Spec RR)]
    [IsMonHom (f.asOver (Spec RR))] :
    ∃ F : Γ(H, ⊤) →ₐc[ℝ] Γ(G, ⊤), ∀ a, F a = f.appTop a := by
  let eG := Langlands.ReductiveGroups.canonicalCoordinateHopfSpecIso RR G
  let eH := Langlands.ReductiveGroups.canonicalCoordinateHopfSpecIso RR H
  let u := eG.hom ≫ Grp.homMk (f.asOver (Spec RR)) ≫ eH.inv
  let ff := AlgebraicGeometry.hopfSpec.fullyFaithful (R := RR)
  let F : Γ(H, ⊤) →ₐc[ℝ] Γ(G, ⊤) := (ff.preimage u).unop.hom
  refine ⟨F, ?_⟩
  have he := congrArg (fun m ↦ m.hom.hom.left) (ff.map_preimage u)
  change Spec.map (CommRingCat.ofHom F.toAlgHom.toRingHom) = G.isoSpec.inv ≫ f ≫ H.isoSpec.hom at he
  rw [← Category.assoc, ← Scheme.isoSpec_inv_naturality f, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] at he
  intro a
  exact congrArg (fun g : Γ(H, ⊤) ⟶ Γ(G, ⊤) ↦ g a) (Spec.map_injective he)

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_hopfCoordinateAlgebra (X : Scheme) [X.Over (Spec RR)] [GrpObj (X.asOver (Spec RR))] [IsAffine X]
    [Smooth (X ↘ Spec RR)] : Algebra.Smooth ℝ Γ(X, ⊤) := by
  apply RingHom.smooth_algebraMap.mp
  have hs := (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp
    (inferInstance : Smooth (X ↘ Spec RR))
  let e := (Scheme.ΓSpecIso RR).commRingCatIsoToRingEquiv
  suffices algebraMap ℝ Γ(X, ⊤) = (X ↘ Spec RR).appTop.hom.comp e.symm.toRingHom by
    rw [this]
    exact (RingHom.Smooth.of_bijective e.symm.bijective).comp hs
  have h : X.isoSpec.inv ≫ (X ↘ Spec RR) =
      Spec.map ((Scheme.ΓSpecIso RR).inv ≫ (X ↘ Spec RR).appTop) := by
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  have he := Spec.map_injective ((Spec.map_preimage_unop _).trans h)
  change algebraMap RR Γ(X, ⊤) = _
  rw [AlgebraicGeometry.algebraMap_presheafObj, he]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A homomorphism of smooth affine real groups is étale if the differential
of its map on real points is bijective at the identity.

Blueprint: unitary_shimura.algebraic_hom_etale
-/
theorem etale_of_bijective_mfderiv_realPointsMap_one [Smooth (G ↘ Spec RR)] [Smooth (H ↘ Spec RR)]
    (f : G ⟶ H) [f.IsOver (Spec RR)] [IsMonHom (f.asOver (Spec RR))]
    (h : Function.Bijective (mfderiv 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
      𝓘(ℝ, Fin (realPointsDimension H) → ℝ) (realPointsMap f) (1 : points ℝ G ℝ))) :
    Etale f := by
  let A := Γ(H, ⊤)
  let B := Γ(G, ⊤)
  obtain ⟨F, hF⟩ := exists_coordinateBialgHom f
  let : Algebra A B := F.toAlgHom.toRingHom.toAlgebra
  let : IsScalarTower ℝ A B := IsScalarTower.of_algebraMap_eq fun x ↦
    (F.toAlgHom.commutes x).symm
  let : Algebra A ℝ := counitAlgebra ℝ A
  let : Algebra B ℝ := counitAlgebra ℝ B
  let : IsScalarTower ℝ A ℝ := IsScalarTower.of_algebraMap_eq fun x ↦
    (Bialgebra.counitAlgHom ℝ A |>.commutes x).symm
  let : IsScalarTower ℝ B ℝ := IsScalarTower.of_algebraMap_eq fun x ↦
    (Bialgebra.counitAlgHom ℝ B |>.commutes x).symm
  let : IsScalarTower A B ℝ := IsScalarTower.of_algebraMap_eq fun a ↦
    (DFunLike.congr_fun F.counitAlgHom_comp a).symm
  let : Algebra.Smooth ℝ A := smooth_hopfCoordinateAlgebra H
  let : Algebra.Smooth ℝ B := smooth_hopfCoordinateAlgebra G
  let d := mfderiv 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
    𝓘(ℝ, Fin (realPointsDimension H) → ℝ) (realPointsMap f) (1 : points ℝ G ℝ)
  let u := realPointTangentCounitDerivationEquiv G
  let v := realPointTangentCounitDerivationEquiv H
  have he : (fun δ : Derivation ℝ B ℝ ↦ δ.compAlgebraMap A) =
      fun δ ↦ v (d (u.symm δ)) := by
    funext δ
    ext a
    change δ (F a) = v (d (u.symm δ)) a
    rw [hF]
    calc
      δ (f.appTop a) = u (u.symm δ) (f.appTop a) := by rw [u.apply_symm_apply]
      _ = v (d (u.symm δ)) a :=
        (realPointTangentLieEquiv_natural G f (u.symm δ) a).symm
  have hδ : Function.Bijective (fun δ : Derivation ℝ B ℝ ↦ δ.compAlgebraMap A) := by
    rw [he]
    exact v.bijective.comp (h.comp u.symm.bijective)
  have hfet : Algebra.FormallyEtale A B :=
    formallyEtale_of_bijective_hopfDerivation_comap ℝ A F (fun _ ↦ rfl) hδ
  have hfp : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation ℝ A B
  have het : Algebra.Etale A B := ⟨hfet, hfp⟩
  apply (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mpr
  have hh : f.appTop.hom = algebraMap A B := RingHom.ext fun a ↦ (hF a).symm
  rw [hh, RingHom.etale_algebraMap]
  exact het

end Langlands.RealCoveringGroups
