import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFaithfulRealization

/-!
# Finite common coverings from the original algebraic Cartan involutions

Compactness of the original compact real form supplies the faithful real
matrix realization. Geometric connectedness supplies separation of regular
functions. Positivity of the original derived Cartan form supplies the
centrality of the solvable radical. These are conclusions of the algebraic
hypotheses, rather than additional hypotheses on the common covering.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Topology LieAlgebra
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "pt" => specOver ℝ ℝ

local instance originalAlgebraicCoverOver (G : Grp (Over (Spec RR))) :
    G.X.left.Over (Spec RR) := ⟨G.X.hom⟩
local instance originalAlgebraicCoverGrpObj (G : Grp (Over (Spec RR))) :
    GrpObj (G.X.left.asOver (Spec RR)) := G.grp
local instance originalAlgebraicCoverSmooth (G : Grp (Over (Spec RR)))
    [h : Smooth G.X.hom] : Smooth (G.X.left ↘ Spec RR) := h
local instance originalAlgebraicCoverConnected (G : Grp (Over (Spec RR)))
    [h : GeometricallyConnected G.X.hom] :
    GeometricallyConnected (G.X.left ↘ Spec RR) := h
local instance originalAlgebraicCoverTopology (G : Grp (Over (Spec RR))) :
    TopologicalSpace (pt ⟶ G.X) := realPointsTopology G.X.left
local instance originalAlgebraicCoverCharts (G : Grp (Over (Spec RR)))
    [IsAffine G.X.left] [Smooth G.X.hom] :
    ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (pt ⟶ G.X) :=
  realPointsChartedSpace G.X.left
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)
local instance originalAlgebraicCoverLieGroup (G : Grp (Over (Spec RR)))
    [IsAffine G.X.left] [Smooth G.X.hom] :
    LieGroup (Chart G) ∞ (pt ⟶ G.X) := realPoints_lieGroup G.X.left
local instance originalAlgebraicCoverTopologicalGroup (G : Grp (Over (Spec RR)))
    [IsAffine G.X.left] [Smooth G.X.hom] : IsTopologicalGroup (pt ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Chart G) ∞
local instance originalAlgebraicCoverT2 (G : Grp (Over (Spec RR))) [IsAffine G.X.left] :
    T2Space (pt ⟶ G.X) := realPoints_t2Space G.X.left
local instance originalAlgebraicCoverAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance
local instance originalAlgebraicCoverRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Derive the faithful smooth inverse-transpose realization and the
centrality of the full solvable radical from the original algebraic
Cartan involution and its compact real form.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_algebraic_cartan_realization
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    HasCentralRadical ℝ (Tangent G) ∧ ContMDiff (Chart G) (Chart G) ∞ θ ∧
      ∃ (n : ℕ) (R : (pt ⟶ G.X) →* (Matrix (Fin n) (Fin n) ℝ)ˣ),
        ContMDiff (Chart G) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R ∧
        Function.Injective R ∧
        ∀ x, (R (θ x) : Matrix (Fin n) (Fin n) ℝ) =
          (↑((R x)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let : IsAlgebraicGroup G.X.left (Spec RR) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : Smooth (G.X.left ↘ Spec RR) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec RR) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  obtain ⟨_, _, _, _, hrad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hreal hc
  have hs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    let i := ϑ.hom.hom.left
    let : i.IsOver (Spec RR) := ⟨Over.w ϑ.hom.hom⟩
    let : IsMonHom (i.asOver (Spec RR)) := by
      change IsMonHom ϑ.hom.hom
      infer_instance
    rw [show (θ : (pt ⟶ G.X) → (pt ⟶ G.X)) = realPointsMap i from funext hreal]
    exact contMDiff_realPointsMap G.X.left i
  obtain ⟨n, F, Q, _, hRc, hRi, hRθ⟩ :=
    exists_faithful_cartanMatrix_of_compact_realForm_of_separates G.X.left ϑ hc
      (compactRealForm_separates_of_complexification_isDomain G.X.left ϑ hϑ
        (isDomain_complexification_of_geometricallyConnected G.X.left))
  let A := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let R : (pt ⟶ G.X) →* Aˣ :=
    (MulAut.conj Q).toMonoidHom.comp (generalLinearRealPointHom G.X.left n F)
  have hR : ContMDiff (Chart G) 𝓘(ℝ, A) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R hRc
  refine ⟨hrad, hs, n, R, hR, hRi, ?_⟩
  intro x
  rw [hreal]
  exact hRθ x

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The original algebraic groups have a connected common covering of
their actual identity components with finite central kernels. The
prescribed local Lie equivalence is expressed through the actual
identity-component inclusion differentials.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_algebraic_identityComponents_finite_common_cover
    (G H : Grp (Over (Spec RR)))
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsAffine H.X.left] [Smooth H.X.hom] [GeometricallyConnected H.X.hom]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (ψ : H ⟶ H) (hψ : ψ ≫ ψ = 𝟙 H)
    (θ : MulAut (pt ⟶ G.X)) (eta : MulAut (pt ⟶ H.X))
    (hθreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hetareal : ∀ x, eta x = x ≫ ψ.hom.hom)
    (hcG : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hcH : @IsCompact (points ℝ H.X.left ℂ) (complexPointsTopology H.X.left)
      {z | z ≫ ψ.hom.hom = points.map ℝ H.X.left Complex.conjAe.toAlgHom z})
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (b : LieSubalgebra ℝ (Tangent H)) [b.IsCartanSubalgebra]
    (ha : ∀ X : a, mfderiv (Chart G) (Chart G) θ 1 (X : Tangent G) = -(X : Tangent G))
    (hb : ∀ X : b, mfderiv (Chart H) (Chart H) eta 1 (X : Tangent H) = -(X : Tangent H))
    (L : Tangent G ≃ₗ⁅ℝ⁆ Tangent H) :
    let G₀ := Subgroup.connectedComponentOfOne (pt ⟶ G.X)
    let H₀ := Subgroup.connectedComponentOfOne (pt ⟶ H.X)
    let : LocallyConnectedSpace (pt ⟶ G.X) :=
      ChartedSpace.locallyConnectedSpace (Fin (realPointsDimension G.X.left) → ℝ) _
    let : LocallyConnectedSpace (pt ⟶ H.X) :=
      ChartedSpace.locallyConnectedSpace (Fin (realPointsDimension H.X.left) → ℝ) _
    let : Fact (IsOpen (G₀ : Set (pt ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let : Fact (IsOpen (H₀ : Set (pt ⟶ H.X))) := ⟨isOpen_connectedComponent⟩
    ∃ (rG : GroupLieAlgebra (Chart G) G₀ ≃ₗ⁅ℝ⁆ Tangent G)
      (rH : GroupLieAlgebra (Chart H) H₀ ≃ₗ⁅ℝ⁆ Tangent H),
      (∀ X, rG X = LieGroups.homLieDifferential
        (I := Chart G) (J := Chart G) G₀.subtype X) ∧
      (∀ X, rH X = LieGroups.homLieDifferential
        (I := Chart H) (J := Chart H) H₀.subtype X) ∧
      let L₀ := rG.trans (L.trans rH.symm)
      ∃ A : LieGroups.LieHomomorphismGraphIntegration L₀.toLieHom,
        let IA := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule
          (LieGroups.lieHomomorphismGraph L₀.toLieHom))
        IsLocalDiffeomorph IA (Chart G) ∞ A.sourceHom ∧
        IsLocalDiffeomorph IA (Chart H) ∞ A.targetHom ∧
        Function.Surjective A.sourceHom ∧ Function.Surjective A.targetHom ∧
        IsCoveringMap (A.sourceHom : A.Carrier → G₀) ∧
        IsCoveringMap (A.targetHom : A.Carrier → H₀) ∧
        A.sourceHom.ker ≤ Subgroup.center A.Carrier ∧
        A.targetHom.ker ≤ Subgroup.center A.Carrier ∧
        Finite A.sourceHom.ker ∧ Finite A.targetHom.ker ∧
        Function.Injective (fun x : A.Carrier ↦ (A.sourceHom x, A.targetHom x)) ∧
        ∀ X, rH (LieGroups.homLieDifferential (I := IA) (J := Chart H) A.targetHom X) =
          L (rG (LieGroups.homLieDifferential (I := IA) (J := Chart G) A.sourceHom X)) := by
  obtain ⟨hradG, hsθ, n, R, hR, hiR, hRθ⟩ :=
    exists_original_algebraic_cartan_realization G ϑ hϑ θ hθreal hcG
  obtain ⟨hradH, hseta, m, Q, hQ, hiQ, hQeta⟩ :=
    exists_original_algebraic_cartan_realization H ψ hψ eta hetareal hcH
  let : HasCentralRadical ℝ (Tangent G) := hradG
  let : HasCentralRadical ℝ (Tangent H) := hradH
  exact exists_original_cartan_identityComponents_finite_common_cover
    n m θ eta hsθ hseta R Q hR hQ hiR hiQ hRθ hQeta a b ha hb L

end Langlands.RealCoveringGroups
