import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteAlgebraicSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
import Mathlib.Algebra.Lie.Weights.IsSimple
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanType
import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths

/-! # Petite extensions on the original compact covering group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups


local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance petiteBorelOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) := ⟨Y.X.hom⟩
local instance petiteBorelGrpObj (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance petiteBorelTopology (Y : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance petiteBorelSmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance petiteBorelCharts (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance petiteBorelLieGroup (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance petiteBorelT2 (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance petiteBorelRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance petiteBorelAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

local notation "𝔤[" g "]" => GroupLieAlgebra (Chart g) (S ⟶ Grp.X g)
local instance petiteBorelFinite (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom] :
    FiniteDimensional ℝ 𝔤[G] :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))
local instance petiteBorelAlgebraicGroup (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : IsAlgebraicGroup G.X.left (Spec R) := {
  toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
  toLocallyOfFiniteType := inferInstance }

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.defProp false in
private def originalPetiteParametrization
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (t : TauCeti.DynkinType) (hsl : t.IsSimplyLaced)
    (hType : ∃ (hSimple : LieAlgebra.IsSimple ℝ 𝔤[G]),
      let := hSimple
      let : IsKilling ℝ 𝔤[G] := inferInstance
      ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
        (htri : IsTriangularizable ℝ a 𝔤[G])
        (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
        (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
        let := ha
        let := htri
        (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤[G]) = -(x : 𝔤[G])) ∧
          ∃ b : (IsKilling.rootSystem a).Base, TauCeti.HasCartanType (IsKilling.rootSystem a) b t) :=
  let Borig := subgroupSchemePoints G B₀ S
  let hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  let hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  let hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  letI : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  let torus := exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  let T := Classical.choose torus
  let hT := (Classical.choose_spec torus).1
  let hSplit := (Classical.choose_spec torus).2.1
  let hTB := (Classical.choose_spec torus).2.2.1
  let hstable := (Classical.choose_spec torus).2.2.2
  let hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  letI : LieAlgebra.IsSimple ℝ 𝔤[G] :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hsimple ϑ hϑ θ hθ hc
  letI : IsKilling ℝ 𝔤[G] := inferInstance
  let hSL : ∀ (a : LieSubalgebra ℝ 𝔤[G]) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a 𝔤[G]]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
      (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤[G]) = -(x : 𝔤[G])) → ∀ i j : a.root,
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j := by
    intro a _ _ hs hsi hneg i j
    obtain ⟨_, a₀, ha₀, htri₀, _, _, hneg₀, b₀, hb₀⟩ := hType
    let := ha₀
    let := htri₀
    obtain ⟨b, hb⟩ := exists_hasCartanType_of_original_antiFixedCartan G ϑ hϑ θ hθ hc hs hsi
      a₀ a (fun x ↦ hneg₀ x) hneg b₀ t hb₀
    let : Nonempty a.root := ⟨i⟩
    exact Langlands.RootData.rootLength_eq_of_hasCartanType_isSimplyLaced
      (IsKilling.rootSystem a) b hb hsl ((IsKilling.rootSystem a).posRootForm ℤ) i j
  exists_petite_parametrization_on_splitCartan G T hT hSplit ϑ hϑ θ hθ Borig hA hc C hp hSL

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Proposition 11.1 of ABPTV for the prescribed Borel and nonlinear
double cover of the split simply connected almost simple real group.

Blueprint: unitary_shimura.genuine_petite_compact_parametrization
-/
theorem exists_original_petite_compact_type_bijection
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (t : TauCeti.DynkinType) (hsl : t.IsSimplyLaced)
    (hType : ∃ (hSimple : LieAlgebra.IsSimple ℝ 𝔤[G]),
      let := hSimple
      let : IsKilling ℝ 𝔤[G] := inferInstance
      ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
        (htri : IsTriangularizable ℝ a 𝔤[G])
        (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
        (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
        let := ha
        let := htri
        (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤[G]) = -(x : 𝔤[G])) ∧
          ∃ b : (IsKilling.rootSystem a).Base, TauCeti.HasCartanType (IsKilling.rootSystem a) b t) :
    type_of% (originalPetiteParametrization G ϑ hϑ θ hθ hc C hp hG B₀ hB t hsl hType) :=
  originalPetiteParametrization G ϑ hϑ θ hθ hc C hp hG B₀ hB t hsl hType

end Langlands.RealCoveringGroups


