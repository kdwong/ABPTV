import Lean
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearRootData
import
  LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearPrincipalSeriesRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CanonicalComplementarySeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelRegularity

/-!
# Application of the original split-linear constructions

The split torus and algebraic Cartan involution construct the actual root,
coroot, integration, rotation and compact subgroup Lie data. The original
smooth closed geometric Borel supplies its actual subgroup Lie structure.
These constructions give the original principal-series restriction and the
literal complementary-series equality on the identity component.

`Multiplicative (Model T)` writes the additive split logarithm as a group
homomorphism. The representation of a character is its usual scalar action.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local notation "RR" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ
local notation "Model" X:arg => (Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Chart" X:arg => 𝓘(ℝ, Model X)
local notation "Tangent" X:arg => GroupLieAlgebra (Chart X) (SR ⟶ Grp.X X)

variable (G : Grp (Over (Spec RR))) (P : Subobject G)
  [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
  (θ : MulAut (SR ⟶ G.X))

local notation "T" => (P : Grp (Over (Spec RR)))
local notation "KC" => cartanFixedSubgroup θ

omit [GeometricallyConnected G.X.hom] in
local instance originalSplitLinearSeriesTopologicalGroup :
    IsTopologicalGroup (SR ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 5000000 in
/-- Construct the prescribed original root and subgroup Lie data and apply
the original pseudospherical restriction theorem. The compact extension and
restricted finite Cartan projection are chosen uniformly in the parameters.
Smoothness and geometric connectedness of the original closed geometric
Borel are derived from its geometric Borel hypothesis.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_splitLinear_principalSeries_restriction
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hBclosed : IsClosedSubgroupScheme G B)
    (hPB : P ≤ B)
    (hA : borelThetaIntersection θ (subgroupSchemePoints G B SR) =
      subgroupSchemePoints G P SR) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T).X.hom := hT.smooth
    let Q := subgroupSchemePoints G B SR
    let M := compactCartanIntersection θ Q
    let iM : M →* Q := Subgroup.inclusion
      ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)
    ∃ (nK : ℕ) (cK : ChartedSpace (Fin nK → ℝ) KC),
      let := cK
      ∃ hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ KC,
        let := hLK
        let : IsTopologicalGroup KC := topologicalGroup_of_lieGroup 𝓘(ℝ, Fin nK → ℝ) ∞
        ∃ hcomp : CompactSpace KC,
          let := hcomp
          ∃ (nB : ℕ) (cB : ChartedSpace (Fin nB → ℝ) Q),
            let := cB
            ∃ hLB : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ Q,
              let := hLB
              ∃ (a : LieSubalgebra ℝ (Tangent G)) (hCartan : a.IsCartanSubalgebra),
                let := hCartan
                ∃ (eA : Tangent T ≃ₗ[ℝ] a)
                  (χ : a.root → CharacterGroup RR T) (c : a.root → CocharacterGroup RR T)
                  (endpoints : a.root → M),
                  (let J : (SR ⟶ (T).X) →* (SR ⟶ G.X) :=
                    ((yonedaGrp.map P.arrow).app (op SR)).hom
                    ∀ v, (eA v : Tangent G) =
                      LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v) ∧
                  (∀ i v, characterTangentFunctional T (χ i) v = i.1 (eA v)) ∧
                  (∀ i, IsAlgebraicCoroot P.arrow (χ i) (c i)) ∧
                  M = KC ⊓ subgroupSchemePoints G P SR ∧
                  (∀ i, (endpoints i : SR ⟶ G.X) =
                    cocharacterRealMap (c i ≫ P.arrow) (-1)) ∧
                  ∃ (m : Q →* M) (logA : Q →* Multiplicative (Model T)),
                    Continuous m ∧
                    ContMDiff 𝓘(ℝ, Fin nB → ℝ) (Chart T) ∞
                      (fun y : Q ↦ (logA y).toAdd) ∧
                    (∀ y : Q,
                      (y : SR ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (SR ⟶ G.X) →
                      (m y : SR ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (SR ⟶ G.X)) ∧
                    (∀ x : M, m (iM x) = x) ∧
                    ∀ δ : M →* ℂˣ, (∀ i, (δ (endpoints i) : ℂ) ≠ -1) →
                      let δrep : Representation ℂ M ℂ :=
                        (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
                          ((Units.coeHom ℂ).comp δ)
                      ∃ mu : Representation ℂ KC ℂ,
                        mu.comp (Subgroup.inclusion
                          ((compactCartanIntersection_eq θ Q).le.trans inf_le_right)) = δrep ∧
                        (∀ x ∈ Subgroup.connectedComponentOfOne KC, mu x = 1) ∧
                        (∀ l : (Subgroup.connectedComponentOfOne (SR ⟶ G.X)).comap
                          (KC).subtype, mu (l : KC) = 1) ∧
                        ∀ positiveRoots : Finset (Model T →ₗ[ℝ] ℝ),
                          (∀ ν : Model T →ₗ[ℝ] ℂ,
                            HasSphericalDistinguishedPrincipalSeriesRestriction
                              (EG := Model G) (EK := Fin nK → ℝ)
                              Q KC M m logA δrep mu positiveRoots ν) ∧
                          let I := Chart G
                          let S := Subgroup.connectedComponentOfOne (SR ⟶ G.X)
                          let : LocallyConnectedSpace (SR ⟶ G.X) :=
                            ChartedSpace.locallyConnectedSpace (Model G) _
                          let : Fact (IsOpen (S : Set (SR ⟶ G.X))) :=
                            ⟨isOpen_connectedComponent⟩
                          let D := Q.comap S.subtype
                          let K₀ := (KC).comap S.subtype
                          let M₀ := M.comap S.subtype
                          let j := S.subtype.subgroupComap Q
                          let V := fun ν : Model T →ₗ[ℝ] ℂ ↦
                            normalizedPrincipalSeries I Q KC m logA δrep positiveRoots ν
                          let : ∀ ν, AddCommGroup (V ν).toSubmodule :=
                            fun ν ↦ Submodule.addCommGroup (R := ℂ) (V ν).toSubmodule
                          ∃ m₀ : D →* M₀,
                            (∀ y : D, (((m₀ y : M₀) : S) : SR ⟶ G.X) = (m (j y) : SR ⟶ G.X)) ∧
                            let V₀ := fun ν : Model T →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries
                              I D K₀ m₀ (logA.comp j) (Representation.trivial ℂ M₀ ℂ)
                              positiveRoots ν
                            let : ∀ ν, AddCommGroup (V₀ ν).toSubmodule :=
                              fun ν ↦ Submodule.addCommGroup (R := ℂ) (V₀ ν).toSubmodule
                            distinguishedComplementarySeries mu
                                (fun ν ↦ (V ν).toRepresentation)
                                (fun ν ↦ normalizedPrincipalSeriesLieAction I Q KC m logA
                                  δrep positiveRoots ν) =
                              distinguishedComplementarySeries (Representation.trivial ℂ K₀ ℂ)
                                (fun ν ↦ (V₀ ν).toRepresentation)
                                (fun ν ↦ normalizedPrincipalSeriesLieAction I D K₀ m₀
                                  (logA.comp j) (Representation.trivial ℂ M₀ ℂ)
                                  positiveRoots ν) := by
  classical
  let := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let := (smooth_geometricallyConnected_of_geometricBorel G B hB).2
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T).X.hom := hT.smooth
  choose nK cK hLK hcomp hs hi hK a hCartan htri eA
      heA ha hab φ rot f χ c hφ hr hf hdf hχ hχall hdχ hcRoot hdc using
    exists_original_splitLinear_root_data G P θ hP hT ϑ hϑ hreal hc
      (subgroupSchemePoints G B SR) hA
  let := cK
  let := hLK
  let : IsTopologicalGroup KC := topologicalGroup_of_lieGroup 𝓘(ℝ, Fin nK → ℝ) ∞
  let := hcomp
  let := hCartan
  let := htri
  refine ⟨nK, cK, hLK, hcomp, ?_⟩
  choose nB cB hLB hBs hBi using
    exists_lieGroup_subgroupSchemeRealPoints G B hBclosed inferInstance
  let := cB
  let := hLB
  refine ⟨nB, cB, hLB, a, hCartan, eA, χ, c, ?_⟩
  choose hM endpoints hend m logA hmc hlogs hmS hret hfull using
    exists_original_linear_principalSeries_restriction G P θ
      (EK := Fin nK → ℝ) (EB := Fin nB → ℝ)
      hP hT ϑ hϑ hreal hc hs hi hK a eA heA ha hab φ rot hφ hr
      f hf hdf χ hχ hχall hdχ c hdc B hB hBclosed hPB hA
  refine ⟨endpoints,
    heA, hdχ, hcRoot, hM, hend, m, logA, hmc, hlogs, hmS, hret, ?_⟩
  intro δ hδ
  choose mu hmuδ hmuK hmuS hmu using hfull δ hδ
  refine ⟨mu, hmuδ, hmuK, hmuS, ?_⟩
  intro positiveRoots
  refine ⟨hmu positiveRoots, ?_⟩
  have hCS := exists_canonicalComplementarySeries_eq_of_distinguished
    (EG := Model G) (EK := Fin nK → ℝ)
    (subgroupSchemePoints G B SR) KC (compactCartanIntersection θ
      (subgroupSchemePoints G B SR)) m logA _ mu positiveRoots hmS hmuS (hmu positiveRoots)
  -- The elaborated proof has the complete target type, checked by the kernel.
  run_tac Lean.Elab.Tactic.withMainContext do
    let h ← Lean.Meta.getLocalDeclFromUserName `hCS
    Lean.Elab.Tactic.closeMainGoal `exact h.toExpr

end Langlands.RealCoveringGroups
