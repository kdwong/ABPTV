import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.CompactBorelExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.BorelSchemeConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.CompatibleBorelTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.StandardSplitBorel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.MatrixJordanExponential

/-!
# The torus of the prescribed Borel from an initial split Cartan

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule TauCeti
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

open scoped RealGroupPoints
attribute [local instance] finiteDimensionalGroupLieAlgebra originalCompactComponentsAlgClosure

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3400000 in
/-- A split Cartan differential supplies a stable split maximal torus
in every prescribed geometric Borel when the Killing form is nondegenerate. -/
theorem exists_stable_splitMaximalTorus_of_initial_splitCartan_of_isKilling
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) :
    letI : IsClosedImmersion T.arrow.hom.hom.left := hT
    letI : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    letI : Smooth (T : Grp (Over S)).X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
        (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule →
      ∃ P : Subobject G, IsGeometricMaximalTorus ℝ ℂ G P ∧
        IsSplitTorus ℝ (P : Grp (Over S)) ∧ P ≤ B ∧
        ∀ x ∈ subgroupSchemePoints G P pt, θ x ∈ subgroupSchemePoints G P pt := by
  classical
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth (T : Grp (Over S)).X.hom := hSplit.smooth
  intro a _ _ ha
  let : GeometricallyConnected (G.X.left ↘ S) := ‹GeometricallyConnected G.X.hom›
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  let : IsAffineHom G.X.hom := isAffineHom_of_isAffine G.X.hom
  let : IsAlgebraicGroup G.X.left S :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  have hf (i : a.root) : ∃ x : a, (i.1 : a →ₗ[ℝ] ℝ) x ≠ 0 := by
    by_contra! hz
    exact a.isNonZero_coe_root i (funext hz)
  obtain ⟨H, hreg⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : a.root ↦ (i.1 : a →ₗ[ℝ] ℝ)) hf
  obtain ⟨P, hP, hsm, hconn, hsolv, hdiff⟩ :=
    exists_solvableSubgroup_with_splitBorel_differential T hT hSplit a ha H hreg
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine (P : Grp (Over S)).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over S)).X.hom := hsm
  let : GeometricallyConnected (P : Grp (Over S)).X.hom := hconn
  let : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsAffine (B : Grp (Over S)).X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth (B : Grp (Over S)).X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let hi := realGroupHom_smooth B.arrow
  let hj := realGroupHom_smooth P.arrow
  let b := (LieGroups.homLieHom (realGroupHom B.arrow) hi).range
  let b₀ := (LieGroups.homLieHom (realGroupHom P.arrow) hj).range
  let : IsSolvable (Tangent (B : Grp (Over S))) := isSolvable_realLie_of_geometricBorel G B hB
  let : IsSolvable b := (LieGroups.homLieHom (realGroupHom B.arrow) hi).isSolvable_range
  obtain ⟨τ, hτd, hinv, hpos, hrad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hθ hc
  let := hrad
  let f := ϑ.hom.hom.left
  let : f.IsOver S := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (f.asOver S) := inferInstanceAs (IsMonHom ϑ.hom.hom)
  have hs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    rw [show (θ : (pt ⟶ G.X) → (pt ⟶ G.X)) = realPointsMap f from funext hθ]
    exact contMDiff_realPointsMap G.X.left f
  have hτinv : Function.Involutive τ := by
    intro x
    rw [hτd, hτd]
    apply mfderiv_one_involutive θ hs
    intro y
    rw [hθ, hθ, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hτ := isCartanInvolution_of_posDef_derived τ hτinv hpos
  let : IsSemisimple ℝ (Tangent G) := LieAlgebra.IsKilling.instSemisimple ℝ (Tangent G)
  obtain ⟨horth, hn⟩ := complexified_splitBorel_orthogonal_le_and_normalizer_eq a H hreg b₀ hdiff
  obtain ⟨n, r, hr, hrs, z, e, _, he, hmat⟩ :=
    exists_original_compactPoint_borelLie_inclusion G.X.left ϑ hϑ θ hθ hs hc τ hτ hτd b b₀ horth hn
  let : IsClosedImmersion r.hom.hom.left := hr
  let E : (ℂ ⊗[ℝ] Tangent G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Tangent G) := e
  have hcomp := complexified_geometricBorel_eq_of_matrixLie_inclusion G B P hB hP hsolv
    r hrs z E hi hj hmat he
  exact exists_stable_splitMaximalTorus_of_splitBorelComparison_of_isKilling G B hB ϑ hϑ θ hθ hc
    a H hreg b₀ hdiff E.symm hcomp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3400000 in
/-- Given a geometrically split almost-simple group, a split torus
whose real differential is a split Cartan supplies a compatible split
maximal torus in every prescribed geometric Borel. -/
theorem exists_stable_splitMaximalTorus_of_initial_splitCartan
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G)
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) :
    letI : IsClosedImmersion T.arrow.hom.hom.left := hT
    letI : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    letI : Smooth (T : Grp (Over S)).X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
        (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule →
      ∃ P : Subobject G, IsGeometricMaximalTorus ℝ ℂ G P ∧
        IsSplitTorus ℝ (P : Grp (Over S)) ∧ P ≤ B ∧
        ∀ x ∈ subgroupSchemePoints G P pt, θ x ∈ subgroupSchemePoints G P pt := by
  let : GeometricallyConnected (G.X.left ↘ S) := ‹GeometricallyConnected G.X.hom›
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  let : IsSimple ℝ (Tangent G) :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hG ϑ hϑ θ hθ hc
  exact exists_stable_splitMaximalTorus_of_initial_splitCartan_of_isKilling
    G B hB ϑ hϑ θ hθ hc T hT hSplit

end Langlands.RealCoveringGroups
