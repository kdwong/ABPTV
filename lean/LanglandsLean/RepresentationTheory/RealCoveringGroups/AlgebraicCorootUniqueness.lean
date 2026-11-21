import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanCoroot

/-!
# Uniqueness of the original algebraic coroot

Home entry: `unitary_shimura.algebraic_coroot_differential`.
The already proved geometric existence-and-uniqueness theorem identifies
any two algebraic coroots for the same original adjoint root. This exposes
the uniqueness part without replacing the original geometric hypotheses.
-/
noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology Opposite Module
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori LieAlgebra
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ContDiff Manifold MonoidalCategory

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "E" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, E Y)

local instance compareCorootOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) := ⟨Y.X.hom⟩
local instance compareCorootGroup (Y : Grp (Over (Spec R))) : GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance compareCorootTopology (Y : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ Y.X) :=
  originalCorootPointTopology Y.X.left
local instance compareCorootStructureSmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance compareCorootCharts (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (E Y) (S ⟶ Y.X) := originalCorootPointCharts Y.X.left
local instance compareCorootLieGroup (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := originalCorootPointLieGroup Y.X.left
local instance compareCorootT2Space (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] :
    T2Space (S ⟶ Y.X) := realPoints_t2Space Y.X.left
local instance compareCorootMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance compareCorootComplexClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

section OriginalRoot

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
variable (P : Subobject G)

local notation "T" => Subobject.underlying.obj P
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)
local notation "𝔞₀" => GroupLieAlgebra (Chart T) (S ⟶ Grp.X T)
local notation "D" => derivedSeries ℝ 𝔤 1

local instance compareCorootFiniteDimensional : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ (E G)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Two algebraic coroots of the same actual adjoint root agree. The
uniqueness is derived from geometric maximality and the compact real form. -/
theorem algebraicCoroot_eq_of_geometricMaximality
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (α : CharacterGroup R T)
    (hα : let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
      let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
      let : Smooth (T).X.hom := hT.smooth
      let : Scheme.Hom.IsOver P.arrow.hom.hom.left (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
      α ≠ (0 : T ⟶ 𝔾ₘ R) ∧
        ∃ X : 𝔤, X ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (T).X.left P.arrow.hom.hom.left α X)
    (c₁ c₂ : CocharacterGroup R T)
    (hc₁ : let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
      let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
      let : Smooth (T).X.hom := hT.smooth
      IsAlgebraicCoroot P.arrow α c₁)
    (hc₂ : let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
      let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
      let : Smooth (T).X.hom := hT.smooth
      IsAlgebraicCoroot P.arrow α c₂) : c₁ = c₂ := by
  obtain ⟨a, ha, htri, hrad, e, he, β, hβ, hβeval, hu, _⟩ :=
    existsUnique_algebraicCoroot_and_mfderiv_eq_of_geometricMaximality
      G P hP hT ϑ hϑ θ hθ B hA hc α hα
  exact hu.unique hc₁ hc₂

end OriginalRoot
end Langlands.RealCoveringGroups



