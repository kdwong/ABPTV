import Lean
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearPseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelProductFactors
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ScalarDistinguishedRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CanonicalComplementarySeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelClosedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelRegularity

/-!
# Application to the original geometric Borel

Closedness of the original Borel inclusion follows from its geometric
Borel hypothesis. The full original construction and principal-series
restriction theorem therefore applies without a further closedness premise.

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
  originalCompactComponentsFinite originalCompactComponentsAlgClosure openSubgroupChartedSpace
  openSubgroupLieGroup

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
local notation "MC" => (KC ⊓ subgroupSchemePoints G P SR)

attribute [local instance] RealGroupPoints.topologicalGroup

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 5000000 in
/-- The original geometric Borel hypothesis supplies closedness, so the
complete original split-linear restriction and complementary-series theorem
holds without an additional closedness premise. All original constructions
and the uniformity in the parameters are retained.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_geometricBorel_principalSeries_restriction
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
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
  have hBclosed := isClosedSubgroupScheme_of_geometricBorel G B hB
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
  let : Smooth (G.X.left ↘ Spec RR) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec RR) := inferInstanceAs (GeometricallyConnected G.X.hom)
  let Q := subgroupSchemePoints G B SR
  let M := compactCartanIntersection θ Q
  have hM : M = MC := by
    change borelThetaIntersection θ Q ⊓ KC = _
    rw [hA, inf_comm]
  let eM : M ≃* ↥MC := MulEquiv.subgroupCongr hM
  let S₀ := Subgroup.connectedComponentOfOne (SR ⟶ G.X)
  let : S₀.Normal := connectedComponentOfOne_normal _
  let q := QuotientGroup.mk' S₀
  let qM := q.comp (MC).subtype
  let qK := q.comp (KC).subtype
  obtain ⟨_, _, _, _, hRad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hreal hc
  let : HasCentralRadical ℝ (Tangent G) := hRad
  obtain ⟨_, _, _, hkerK, mOld, hmOld, hcriteria, hcompactCriteria⟩ :=
    original_linear_pseudospherical_types G P θ (IK := 𝓘(ℝ, Fin nK → ℝ)) hP hT
      ϑ hϑ hreal hc hs hi hK a eA heA ha hab φ rot hφ hr f hf hdf χ hχ hχall hdχ c hdc
  specialize hcompactCriteria (V := ℂ)
  obtain ⟨hMmeetOld, _⟩ :=
    exists_original_compactCartan_mem_connectedComponent G P θ hP hT ϑ hϑ hreal hc hs hi
      a eA heA ha hab φ rot hφ hr f hf hdf χ hχ hχall hdχ
  have hmeet (g : SR ⟶ G.X) : ∃ x : M, (x : SR ⟶ G.X) ∈ connectedComponent g := by
    obtain ⟨x, hx⟩ := hMmeetOld g
    exact ⟨eM.symm x, hx⟩
  let tIncl : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
  have hrange : (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
      tIncl).toLinearMap.range = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨v, rfl⟩
      exact (heA v) ▸ (eA v).property
    · intro hX
      obtain ⟨v, hv⟩ := eA.surjective ⟨X, hX⟩
      exact ⟨v, (heA v).symm.trans (congrArg Subtype.val hv)⟩
  have hfn (i : a.root) : f i ≠ 1 := by
    intro hi₀
    apply (hφ i).2.1
    apply LieHom.ext
    intro Y
    obtain ⟨X, rfl⟩ := sl2TangentLieEquiv.surjective Y
    have hd := hdf i X
    rw [hi₀] at hd
    change mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G)
      (fun _ : RealCoveringGroup.RealSL 2 ↦ (1 : SR ⟶ G.X)) 1 X =
        φ i (sl2TangentLieEquiv X) at hd
    rw [mfderiv_const] at hd
    change (0 : Tangent G) = φ i (sl2TangentLieEquiv X) at hd
    change φ i (sl2TangentLieEquiv X) = (0 : Tangent G)
    exact hd.symm
  have hdf' (i : a.root)
      (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)) :
      LieGroups.homLieDifferential (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := Chart G) (f i) X =
        φ i (sl2TangentLieEquiv X) := hdf i X
  have hE (i : a.root) : φ i sl2E ∈ rootSpace a (i.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace (Tangent G) _ (hφ i).2.2.2.1
  have hF (i : a.root) : φ i sl2F ∈ rootSpace a (-(i.1 : a → ℝ)) :=
    mem_rootSpace_sl2F_of_involution a (mulAutDifferential θ hs hi) ha
      (i.1 : a → ℝ) (φ i)
      (hφ i).2.2.2.1 (hφ i).2.2.2.2.2
  obtain ⟨m, logA, hmc, hlogs, hmS, hret, b, k, hbs, hks, hbk, _⟩ :=
    exists_geometricBorel_smooth_product_factors_with_cartan_retraction
      B P hB hBclosed hP.1 hT hPB a hrange f φ hf hfn hdf' hE hF
      ϑ hϑ θ hreal hc hA (EB := Fin nB → ℝ) (EK := Fin nK → ℝ)
  let endpoints (i : a.root) : M := eM.symm (mOld i)
  refine ⟨endpoints, heA, hdχ, hcRoot, hM, hmOld, m, logA, hmc, hlogs, hmS, hret, ?_⟩
  intro δ hδ
  let δrep : Representation ℂ M ℂ :=
    (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp δ)
  let δOld := δ.comp eM.symm.toMonoidHom
  have hδOld : ∀ i, (δOld (mOld i) : ℂ) ≠ -1 := hδ
  have htrivOld : ∀ x ∈ qM.ker, δOld x = 1 :=
    (hcriteria δOld).2.1.mp ((hcriteria δOld).1.mp hδOld)
  have htriv (x : M) (hx : (x : SR ⟶ G.X) ∈ S₀) : δ x = 1 := by
    have hxOld : eM x ∈ qM.ker := by
      apply MonoidHom.mem_ker.mpr
      exact (QuotientGroup.eq_one_iff _).mpr hx
    have h := htrivOld (eM x) hxOld
    change δ (eM.symm (eM x)) = 1 at h
    simpa only [eM.symm_apply_apply] using h
  have hδrep (x : M) (hx : (x : SR ⟶ G.X) ∈ S₀) : δrep x = 1 := by
    change algebraMap ℂ (Module.End ℂ ℂ) (δ x : ℂ) = 1
    rw [htriv x hx, Units.val_one, map_one]
  have hMK : M = Q ⊓ KC := compactCartanIntersection_eq θ Q
  obtain ⟨mu, hmuδ, hmuS⟩ :=
    exists_compactRepresentation_of_trivial_on_ambientIdentityComponent
      KC M (hMK.le.trans inf_le_right) hmeet δrep hδrep
  have hmuK : ∀ x ∈ Subgroup.connectedComponentOfOne KC, mu x = 1 := by
    intro x hx
    have hxQ : x ∈ qK.ker := hkerK.symm ▸ hx
    have hxG : (x : SR ⟶ G.X) ∈ S₀ :=
      (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hxQ)
    exact hmuS ⟨x, hxG⟩
  refine ⟨mu, hmuδ, hmuK, hmuS, ?_⟩
  intro positiveRoots
  obtain ⟨hfinite, hsquare⟩ :=
    compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ Q hA
  let : Finite M := hfinite
  have hmu (ν : Model T →ₗ[ℝ] ℂ) :
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := Model G) (EK := Fin nK → ℝ)
        Q KC M m logA δrep mu positiveRoots ν := by
    have hfull := hasSphericalDistinguishedPrincipalSeriesRestriction_of_cartan_retraction
      Q KC M hMK hsquare hmeet m logA hmc hlogs hret hmS b k
        (fun g ↦ (hbk g).1) hbs hks mu hmuS positiveRoots ν
    dsimp only at hfull
    rw [hmuδ] at hfull
    exact hfull
  refine ⟨hmu, ?_⟩
  have hCS := exists_canonicalComplementarySeries_eq_of_distinguished
    (EG := Model G) (EK := Fin nK → ℝ)
    (subgroupSchemePoints G B SR) KC (compactCartanIntersection θ
      (subgroupSchemePoints G B SR)) m logA _ mu positiveRoots hmS hmuS (hmu)
  -- The elaborated proof has the complete target type, checked by the kernel.
  run_tac Lean.Elab.Tactic.withMainContext do
    let h ← Lean.Meta.getLocalDeclFromUserName `hCS
    Lean.Elab.Tactic.closeMainGoal `exact h.toExpr

end Langlands.RealCoveringGroups
