import LanglandsLean.AlgebraicGroups.ReductiveGroups.SplitMaximalTorusRestriction
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The original split torus in the imaginary-parameter Levi
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] algebraicCentralizerOver algebraicCentralizerGrpObj
  algebraicCentralizerSmooth algebraicCentralizerTopology algebraicCentralizerCharts
  algebraicCentralizerLieGroup algebraicCentralizerT2 algebraicCentralizerMinSmoothness
  algebraicCentralizerFiniteDimensional

local instance imaginaryLeviMaximalTorusAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
/-- The original split torus, with its inclusion in the algebraic
centralizer of the exponential of a tangent Cartan element, is split
and geometrically maximal in that centralizer.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem exists_original_splitMaximalTorus_exp_centralizer
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S))) (H : Tangent G) :
    let T := (P : Grp (Over S))
    let : Smooth T.X.hom := hT.smooth
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let j : (pt ⟶ T.X) →* (pt ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
    H ∈ (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap.range →
      let L := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)
      ∃ h : P ≤ L,
        let Q := Subobject.mk (Subobject.ofLE P L h)
        IsSplitTorus ℝ (Q : Grp (Over S)) ∧
          IsGeometricMaximalTorus ℝ ℂ (L : Grp (Over S)) Q := by
  intro T _ _ _ j hH L
  have hm := mem_algebraicCentralizer_exp_splitTorus P.arrow hT H hH
  have h : P ≤ L := by
    change P ≤ algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)
    rw [algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff] at hm
    apply Subobject.le_of_factors
    apply equalizerSubobject_factors
    apply Grp.hom_ext
    exact hm
  refine ⟨h, IsSplitTorus.of_iso ℝ (Subobject.underlyingIso (Subobject.ofLE P L h)) hT, ?_⟩
  exact hP.restrict (isClosedSubgroupScheme_algebraicRealPointCentralizer G _) h

end Langlands.RealCoveringGroups
