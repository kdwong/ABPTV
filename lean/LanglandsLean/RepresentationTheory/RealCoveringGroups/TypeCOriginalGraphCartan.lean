import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalGraphCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactDeterminantComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedPhaseWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticPrescribedFullTurns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticPseudosphericalCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelCartanIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.OriginalCompatibleTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticDiagonalExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalCompactImage

/-! # The split Cartan on the symplectic graph

Home node: unitary_shimura.symplectic_matrix_cartan.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Scheme LieAlgebra LieGroups LieModule Matrix TauCeti
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori RealCoveringGroup
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

section General

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
  {E H G E' H' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [Group G'] [TopologicalSpace G'] [ChartedSpace H' G'] [LieGroup J ∞ G']
  [BoundarylessManifold J G'] [T2Space G']

local notation "M" => Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℝ
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp Idx ℝ

local instance (priority := 2000) graphCartanMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance graphCartanMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ M

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The matrix inverse image of the diagonal subgroup is the inverse image
of the centralizer of the exponentials of the corresponding Lie subalgebra.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem symplecticGraph_comap_diagonal_eq_comap_expCentralizer
    (p : G →* G') (hp : ContMDiff I J ∞ p)
    (hsurj : Function.Surjective (homLieDifferential (I := I) (J := J) p))
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (F : G →* Matrix.symplecticGroup Idx ℝ) (hF : ∀ x, (F x : M) = (f x : M))
    (d : GroupLieAlgebra J G' ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hD : ∀ X, matrixGroupLieDifferential f hf X = (d (homLieDifferential (I := I) (J := J) p X) : M))
    (a : LieSubalgebra ℝ (GroupLieAlgebra J G')) (ha : ∀ Y, Y ∈ a ↔ (d Y : M).IsDiag) :
    (symplecticDiagonalMatrixSubgroup Idx).comap F =
      (Subgroup.centralizer (lieGroupExp (I := J) '' (a : Set (GroupLieAlgebra J G')))).comap p := by
  ext g
  change F g ∈ symplecticDiagonalMatrixSubgroup Idx ↔ _
  rw [mem_symplecticDiagonalMatrixSubgroup_iff_commutes_diagonal_lie]
  simpa only [hF, Subgroup.mem_comap] using matrixGraph_commutes_diagonal_iff_mem_expCentralizer p f d
    (symplecticMatrixHom_conjugation_eq_adjoint p hp hsurj f hf d hD) a ha g

end General

section OriginalGroup

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure openSubgroupChartedSpace openSubgroupLieGroup

local notation "RR" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

private abbrev typeCGraphCartanRealMap {Q G : Grp (Over (Spec RR))} (i : Q ⟶ G) :
    (Sℝ ⟶ Q.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map i).app (op Sℝ)).hom

variable (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local instance typeCGraphCartanGeometricallyConnected :
    GeometricallyConnected (G.X.left ↘ Spec RR) := by
  change GeometricallyConnected G.X.hom
  infer_instance

local notation "𝔤" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ G.X)

local instance typeCGraphCartanTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞

local instance (priority := 2000) typeCGraphCartanMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5100000 in
/-- On the symplectic graph of the original real identity component,
the two split Cartan subgroups have the same inverse image. The
matrix projection contains the entire diagonal symplectic Cartan.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem typeCOriginalSymplecticGraph_comap_cartan_and_diagonal_le_range
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec RR))))
    {r : ℕ} (hr : 0 < r) (θ : MulAut (Sℝ ⟶ G.X))
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm) :
    let T := (P : Grp (Over (Spec RR)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let J := Fin r
    let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
    let L := skewAdjointMatricesLieSubalgebra (Matrix.J J ℝ)
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype
    ∀ (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤],
      (homLieDifferential (I := Iₐ T) (J := Iₐ G)
        (typeCGraphCartanRealMap P.arrow)).toLinearMap.range =
        a.toSubmodule →
      ∀ (d : 𝔤 ≃ₗ⁅ℝ⁆ L) (e : GroupLieAlgebra (Iₐ G) C ≃ₗ⁅ℝ⁆ L),
        (∀ X, X ∈ a ↔ (d X : M).IsDiag) →
        (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) →
        let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp (L.incl.comp e.toLieHom)
        ∀ A : LieHomomorphismGraphIntegration φ,
          let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
          let p := A.sourceHom
          let f := A.targetHom
          let dp := homLieDifferential (I := Iₑ) (J := Iₐ G) p
          ∀ (F : A.Carrier →* Matrix.symplecticGroup J ℝ),
            (∀ x, (F x : M) = (f x : M)) →
            (∀ X, matrixGroupLieDifferential f A.contMDiff_targetHom X = (d (di (dp X)) : M)) →
            (∀ X : 𝔤, ∃ Y : GroupLieAlgebra Iₑ A.Carrier,
              di (dp Y) = X ∧ ∀ t : ℝ,
                (p (lieGroupExp (I := Iₑ) (t • Y))).val = lieGroupExp (I := Iₐ G) (t • X) ∧
                (F (lieGroupExp (I := Iₑ) (t • Y)) : M) = NormedSpace.exp (t • (d X : M))) →
            (symplecticDiagonalMatrixSubgroup J).comap F =
                (subgroupSchemePoints G P Sℝ).comap (C.subtype.comp p) ∧
              symplecticDiagonalMatrixSubgroup J ≤ F.range := by
  intro T _ _ _ J M L C _ _ di a _ _ ha d e hdiag hθd φ A Iₑ p f dp F hF hD hExp
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (Iₐ G) (Iₐ G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let p₀ := C.subtype.comp p
  have hp₀ : ContMDiff Iₑ (Iₐ G) ∞ p₀ := hC.contMDiff.comp A.contMDiff_sourceHom
  have hdp (Y : GroupLieAlgebra Iₑ A.Carrier) :
      homLieDifferential (I := Iₑ) (J := Iₐ G) p₀ Y = di (dp Y) := by
    rw [homLieDifferential_comp p C.subtype A.contMDiff_sourceHom hC.contMDiff]
    rfl
  have hsurj : Function.Surjective (homLieDifferential (I := Iₑ) (J := Iₐ G) p₀) := by
    intro X
    obtain ⟨Y, hY, _⟩ := hExp X
    exact ⟨Y, (hdp Y).trans hY⟩
  constructor
  · rw [symplecticGraph_comap_diagonal_eq_comap_expCentralizer p₀ hp₀ hsurj f
      A.contMDiff_targetHom F hF d (fun Y ↦ (hdp Y).symm ▸ hD Y) a hdiag]
    rw [centralizer_splitCartan_exponentials_eq_splitTorus P hP hT a ha]
  · have hK := typeCOriginalSymplecticGraph_image_fixed_eq_compact G hr θ hs hi
      d e hθd A F hF hD hExp
    apply symplecticDiagonalMatrixSubgroup_le_range_of_exp_and_compact F
    · intro g hg
      have hg' : g ∈ F '' {x | θ (p x).val = (p x).val} := hK.symm ▸ hg
      obtain ⟨x, _, hx⟩ := hg'
      exact ⟨x, hx⟩
    · intro Z _
      obtain ⟨Y, _, hY⟩ := hExp (d.symm Z)
      refine ⟨lieGroupExp (I := Iₑ) Y, ?_⟩
      simpa only [one_smul, LieEquiv.apply_symm_apply] using (hY 1).2


set_option quotPrecheck false
attribute [local instance] originalRealLieSimplicityFinite

variable {UCover : Type*} [Group UCover] [TopologicalSpace UCover] [IsTopologicalGroup UCover]
  [T2Space UCover] [ConnectedSpace UCover]
  (C : AlgebraicDoubleCover (Sℝ ⟶ G.X) UCover)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Lemma 12.5 for the connected double cover of the real symplectic group,
using the split Cartan and compact root rotations attached to the prescribed
Borel. The resulting matrix coordinates preserve the original compact
subgroup, finite Cartan, and normalizer quotient.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem exists_original_typeC_metaplecticPetiteTable
    (hp : IsCoveringMap (C.proj : UCover → (Sℝ ⟶ G.X))) : ∀
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (n : ℕ) (eSp : (Sℝ ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (n + 1)) ℝ),
    let J := Fin (n + 1)
    let B := subgroupSchemePoints G B₀ Sℝ
    let A₀ := borelThetaIntersection θ B
    let K₀ := cartanFixedSubgroup θ
    let M₀ := compactCartanIntersection θ B
    let A := symplecticDiagonalMatrixSubgroup J
    let K := symplecticOrthogonalSubgroup J
    ∃ (eG : (Sℝ ⟶ G.X) ≃ₜ* Matrix.symplecticGroup J ℝ),
      (∀ x, x ∈ A₀ ↔ eG x ∈ A) ∧ (∀ x, x ∈ K₀ ↔ eG x ∈ K) ∧
      let D := symplecticCoverOfEquiv C eG.toMulEquiv
      ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A₀)
        (cK : ChartedSpace (Fin nK → ℝ) (C.preimage K₀)),
        let := cA
        let := cK
        let IA := 𝓘(ℝ, Fin nA → ℝ)
        let IK := 𝓘(ℝ, Fin nK → ℝ)
        ∃ (hLA : LieGroup IA ∞ A₀) (hLK : LieGroup IK ∞ (C.preimage K₀))
          (hcomp : CompactSpace (C.preimage K₀)),
          let := hLA
          let := hLK
          let := hcomp
          ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
            (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ)
            (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm),
            let := ha
            ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
              (rot : a.root → ℝ → C.preimage K₀)
              (hR : IsNormalizedRootFamily (IG := Iₐ G) (IK := IK) (IA := IA)
                C B K₀ M₀ θ hs hi a φ rot),
              ∃ (mK : ℕ) (c' : ChartedSpace (Fin mK → ℝ) ↥(Subgroup.comap D.proj K)),
                let := c'
                let IC := 𝓘(ℝ, Fin mK → ℝ)
                ∃ (hL' : LieGroup IC ∞ ↥(Subgroup.comap D.proj K)),
                  let := hL'
                  ∃ (ek : ↥(C.preimage K₀) ≃* ↥(Subgroup.comap D.proj K))
                    (eℂ : (ℂ ⊗[ℝ] GroupLieAlgebra IC ↥(Subgroup.comap D.proj K)) ≃ₗ⁅ℂ⁆ Matrix J J ℂ)
                    (χ : Bool → (Subgroup.comap D.proj K →* ℂˣ)),
                    (∀ u : C.preimage K₀, (ek u : UCover) = u.val) ∧
                    ContMDiff IK IC ∞ ek ∧ ContMDiff IC IK ∞ ek.symm ∧
                    (∀ ε, Continuous (χ ε) ∧ χ ε (preimageCover D K).z = -1) ∧
                    (∀ ε u, (χ ε u : ℂ) ^ 2 =
                      if ε then (symplecticCompactDeterminant J ((D.proj.subgroupComap K) u) : ℂ)
                      else ((symplecticCompactDeterminant J ((D.proj.subgroupComap K) u) : ℂ))⁻¹) ∧
                    (∃ j : C.preimage M₀ →* D.preimage K, (∀ u : C.preimage M₀, (j u : UCover) = u.val) ∧
                      Function.Injective (fun ε ↦ (χ ε).comp j) ∧
                      ∀ σ : FDRep ℂ (C.preimage M₀),
                        (preimageCover C M₀).IsGenuine σ.ρ ∧ IsPseudosphericalMType hR σ.ρ ↔
                          Representation.IsIrreducible σ.ρ ∧
                            ∃ ε, ∀ u v, σ.ρ u v = (χ ε (j u) : ℂ) • v) ∧
                    IsTypeCMetaplecticPetiteTable D
                      (fun α ↦ rootCompactGenerator (fun t ↦ ek (rot α t))
                        (by rw [(hR.2.2.2.2.2 α).2.1.2.1, map_one])) eℂ χ := by
  classical
  intro hG ϑ hϑ θ hθ hc B₀ hB n eSp J B A₀ K₀ M₀ A K
  let : Smooth (G.X.left ↘ Spec RR) := ‹Smooth G.X.hom›
  let : GeometricallyConnected (G.X.left ↘ Spec RR) := typeCGraphCartanGeometricallyConnected G
  let : ChartedSpace (E G) UCover := localHomeomorphPullbackChartedSpace hp.isLocalHomeomorph
  let : LieGroup (Iₐ G) ∞ UCover := localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph
  have hC : IsLieGroupDoubleCover (IG := Iₐ G) (IE := Iₐ G) C :=
    ⟨hp, (localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph).contMDiff⟩
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hG.hasSplitMaximalTorus
  obtain ⟨P, hP, hT, hPB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA₀ := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G P B₀ hP hT hB hPB ϑ hϑ θ hθ hc hstable
  let T := (P : Grp (Over (Spec RR)))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hi, hrad, φ, rot, ξ, c, f, F, hR,
    _, _, _, _, hf, hdf, hF, hproj, hprojK, hneg, hlength, hG2, eA, heA, _⟩ :=
      exists_original_metaplectic_root_criterion G P hP hT ϑ hϑ θ hθ B hA₀ hc C hC hsimple
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := ha
  let := hrad
  let := hR.2.2.2.2.1
  let := isSimple_realLie_of_geometricallyAlmostSimple G hsimple
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let BMat := Matrix (J ⊕ J) (J ⊕ J) ℝ
  let Δ := mulAutDifferential θ hs hi
  have hab (X Y : a) : ⁅(X : 𝔤), (Y : 𝔤)⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero a a X Y)
  obtain ⟨eG, d, hθd, hd, hde⟩ := exists_typeCOriginal_symplectic_equiv_matching_cartan
    G ϑ hϑ θ hθ hc hs hi eSp a hneg hab
  obtain ⟨_, ρSp, hρSp, hρSpi, hρSpval, _⟩ :=
    exists_symplecticLieEquiv_of_continuous_group_iso (Iₐ G) eG
  have hDSp (X : 𝔤) : matrixGroupLieDifferential ρSp hρSp X = (d X : BMat) := by
    exact matrixGroupLieDifferential_eq_of_exp ρSp hρSp X (d X : BMat)
      (fun t ↦ (hρSpval _).symm.trans (hde X t))
  let jA : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
  let dA := LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) jA
  have hLie : dA.toLinearMap.range = a.toSubmodule := by
    rw [show dA.toLinearMap = a.toSubmodule.subtype.comp eA.toLinearMap from
      LinearMap.ext fun X ↦ (heA X).symm,
      LinearMap.range_comp_of_range_eq_top _ eA.range, Submodule.range_subtype]
  have hA (x : Sℝ ⟶ G.X) : x ∈ A₀ ↔ eG x ∈ A := by
    rw [show A₀ = subgroupSchemePoints G P Sℝ from hA₀]
    have h := symplecticGraph_comap_diagonal_eq_comap_expCentralizer
      (MonoidHom.id (Sℝ ⟶ G.X)) contMDiff_id
      (by rw [LieGroups.homLieDifferential_id]; exact Function.surjective_id)
      ρSp hρSp eG.toMonoidHom hρSpval d
      (fun X ↦ by rw [LieGroups.homLieDifferential_id]; exact hDSp X) a hd
    rw [← centralizer_splitCartan_exponentials_eq_splitTorus P hP.1 hT a hLie]
    exact ((SetLike.ext_iff.mp h) x).symm
  have hKmap : K₀.map eG.toMonoidHom = K := by
    apply SetLike.coe_injective
    change eG '' {x | θ x = x} = (K : Set _)
    exact symplecticGraph_image_fixed_eq_compact (0 : J)
      (MonoidHom.id (Sℝ ⟶ G.X)) contMDiff_id
      (by rw [LieGroups.homLieDifferential_id]; exact Function.surjective_id)
      ρSp hρSp eG.toMonoidHom hρSpval d
      (fun X ↦ by rw [LieGroups.homLieDifferential_id]; exact hDSp X) θ hs hi hθd
      (fun X ↦ ⟨lieGroupExp (I := Iₐ G) X, rfl, by
        change (eG (lieGroupExp (I := Iₐ G) X) : BMat) = NormedSpace.exp (d X : BMat)
        simpa only [one_smul] using hde X 1⟩)
  have hK (x : Sℝ ⟶ G.X) : x ∈ K₀ ↔ eG x ∈ K := by
    rw [← hKmap]
    exact (Subgroup.mem_map_iff_mem (f := eG.toMonoidHom) eG.injective).symm
  let D := symplecticCoverOfEquiv C eG.toMulEquiv
  have hpD : IsCoveringMap (D.proj : UCover → Matrix.symplecticGroup J ℝ) :=
    hp.homeomorph_comp eG.toHomeomorph
  have hkEq : C.preimage K₀ = D.preimage K := by ext u; exact hK (C.proj u)
  let ek := MulEquiv.subgroupCongr hkEq
  let : ConnectedSpace (C.preimage K₀) :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  let : ConnectedSpace (D.preimage K) := hkEq ▸ inferInstanceAs (ConnectedSpace (C.preimage K₀))
  obtain ⟨mK, c', hL'⟩ := exists_symplecticOrthogonalSubgroup_lieStructure (n + 1)
  let := c'
  let := hL'
  let IC := 𝓘(ℝ, Fin mK → ℝ)
  let : CompactSpace K₀ := cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  let : CompactSpace K := by
    apply isCompact_iff_compactSpace.mp; rw [← hKmap]
    exact (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K₀)).image eG.continuous
  let : PathConnectedSpace K := pathConnectedSpace_symplecticOrthogonalSubgroup
  let : ConnectedSpace K := PathConnectedSpace.connectedSpace
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup IC ∞
  let cD := coverPreimageChartedSpace (V := Fin mK → ℝ) D K hpD
  let : ChartedSpace (Fin mK → ℝ) ↥(Subgroup.comap D.proj K) := cD
  let hLD := coverPreimage_lieGroup (V := Fin mK → ℝ) D K hpD
  let : LieGroup IC ∞ ↥(Subgroup.comap D.proj K) := hLD
  let pK := D.proj.subgroupComap K
  have hloc : IsLocalDiffeomorph IC IC ∞ pK :=
    coverPreimage_proj_isLocalDiffeomorph (V := Fin mK → ℝ) D K hpD
  have hek : ContMDiff IK IC ∞ ek := TauCeti.Lie.contMDiff_of_continuous_monoidHom ek.toMonoidHom
      (continuous_subtype_val.subtype_mk _)
  have heki : ContMDiff IC IK ∞ ek.symm :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ek.symm.toMonoidHom
      (continuous_subtype_val.subtype_mk _)
  let liftedRotation (α : a.root) (t : ℝ) := ek (rot α t)
  let b := C.proj.comp (C.preimage K₀).subtype
  have hφ (α : a.root) := (hR.2.2.2.2.2 α).1
  have hr (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have hγ (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IC ∞ (liftedRotation α) := hek.comp (hr α).1
  have h₀ (α : a.root) : liftedRotation α 0 = 1 := by
    change ek (rot α 0) = 1; rw [(hr α).2.1, map_one]
  have hadd (α : a.root) (s t : ℝ) :
      liftedRotation α (s + t) = liftedRotation α s * liftedRotation α t := by
    change ek (rot α (s + t)) = ek (rot α s) * ek (rot α t); rw [(hr α).2.2.1, map_mul]
  have hπ (α : a.root) : (eG (C.proj (rot α Real.pi : UCover)) : BMat).IsDiag :=
    (hA _).mp (show C.proj (rot α Real.pi : UCover) ∈ M₀ from (hR.2.2.2.2.2 α).2.2).1
  have hper (α : a.root) : pK (liftedRotation α (2 * Real.pi)) = 1 := by
    apply Subtype.ext
    change eG (b (rot α (2 * Real.pi))) = 1
    simpa only [sl2Rotation_two_pi, map_one] using congrArg eG
      (congrFun ((hr α).project_eq_map_sl2Rotation hprojK (f α) (hf α) (hdf α)) (2 * Real.pi))
  let projectedRotation (α : a.root) := pK ∘ liftedRotation α
  have hη (α : a.root) (t : ℝ) :=
    typeCPrescribedRootRotation_matrix_exponential b hprojK eG.toMulEquiv d hde (φ α) (rot α) (hr α) t
  have hsη (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IC ∞ (projectedRotation α) := hloc.contMDiff.comp (hγ α)
  have h0η (α : a.root) : projectedRotation α 0 = 1 := by simp [projectedRotation, h₀]
  obtain ⟨hphase, hβ, shortRotation, h0ω, hsω, hω, hshort⟩ :=
    exists_typeC_metaplectic_coordinate_curves b d a hd θ hs hi hneg φ hφ projectedRotation hη hsη h0η
  choose l r k hlr hk hroot using fun α ↦
    typeCNormalizedRootGenerator_eq_root_pair b d a (fun H hH ↦ (hd H).mp hH)
      θ hs hi hneg α (φ α) (hφ α)
  have hexp (α : a.root) (t : ℝ) : (projectedRotation α t).val.val = NormedSpace.exp (t •
      (k α • symplecticMatrixRootVector (l α) (r α) -
        (k α)⁻¹ • symplecticMatrixRootVector (r α) (l α))) := by
    change (eG.toMulEquiv (b (rot α t)) : BMat) = _
    rw [hη, hroot]
  have hEntry (x y : J ⊕ J) : ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val x y) :=
    contMDiff_symplecticOrthogonalSubgroup_entry x y
  obtain ⟨e, he⟩ := exists_typeC_actualCompactLieComplexification hEntry hβ shortRotation hsω h0ω hω
  let Q := IsKilling.rootSystem a
  let met (α : a.root) := IsMetaplecticRankOneMap
    (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := Iₐ G) sl2DoubleCover (F α)
  have hmet : ∃ α : a.root, met α := by
    obtain ⟨α₀, _⟩ := hphase (0 : J)
    by_cases h : Q.IsG2
    · exact ⟨α₀, hG2 h α₀⟩
    · obtain ⟨α, _, hα⟩ := Finset.exists_max_image Finset.univ
        (fun β : a.root ↦ (Q.posRootForm ℤ).rootLength β) ⟨α₀, Finset.mem_univ _⟩
      exact ⟨α, (hlength ((RootPairing.not_isG2_iff_isNotG2 Q).mp h) α).mpr
        (fun β ↦ hα β (Finset.mem_univ _))⟩
  have hne : ∃ α, (rot α Real.pi : UCover) ^ 2 ≠ 1 := by
    obtain ⟨α, hα⟩ := hmet
    refine ⟨α, fun hh ↦ ?_⟩
    have hz := (prescribedRootElements_sq_eq_kernel_iff_isMetaplectic
      hR hp hprojK f hf hdf F hproj hF α).mpr hα
    exact C.z_ne_one ((congrArg (fun u : C.preimage M₀ ↦ (u : UCover)) hz).symm.trans hh)
  obtain ⟨L, ⟨hL, hLp⟩, _⟩ := existsUnique_symplecticCoordinateRotationsLift D hpD
  obtain ⟨hshape, hdiff, hfull⟩ := symplectic_prescribed_endpoints_and_fullTurns
    C K₀ hp eG d hde L hL hLp a hd θ hs hi hneg φ hφ rot hr hπ hne
  let j : K →* (Sℝ ⟶ G.X) := eG.symm.toMonoidHom.comp K.subtype
  have hj : ContMDiff IC (Iₐ G) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom j (eG.symm.continuous.comp continuous_subtype_val)
  let : Finite j.ker := by
    rw [j.ker_eq_bot_iff.mpr (eG.symm.injective.comp Subtype.val_injective)]; infer_instance
  have hjd : Function.Injective (LieGroups.homLieDifferential (I := IC) (J := Iₐ G) j) :=
    injective_mfderiv_of_finite_ker j hj
  have hjθ (u : K) : θ (j u) = j u := by
    apply (mem_cartanFixedSubgroup θ (j u)).mp; apply (hK _).mpr; change eG (eG.symm u.val) ∈ K
    rw [eG.apply_symm_apply]; exact u.property
  have hjfix (X : GroupLieAlgebra IC K) :
      Δ (LieGroups.homLieDifferential (I := IC) (J := Iₐ G) j X) =
        LieGroups.homLieDifferential (I := IC) (J := Iₐ G) j X := by
    have h : θ.toMonoidHom.comp j = j := MonoidHom.ext hjθ
    have hd' := LieGroups.homLieDifferential_comp j θ.toMonoidHom hj hs
    rw [h] at hd'; exact (DFunLike.congr_fun hd' X).symm
  let : Finite ρSp.ker := by
    rw [ρSp.ker_eq_bot_iff.mpr hρSpi]
    infer_instance
  have hρd := injective_mfderiv_of_finite_ker ρSp hρSp
  have hΔ : IsCartanInvolution Δ :=
    isCartanInvolution_of_posDef_derived Δ (mfderiv_one_involutive θ hs hR.2.2.1)
      (posDef_derived_cartanForm_of_faithful_matrix Δ
        ((LieAlgebra.Symplectic.sp J ℝ).incl.comp d.toLieHom)
        (Subtype.val_injective.comp d.injective) hθd)
  let pL : Multiplicative (J → ℝ) →* D.preimage K := L.codRestrict _ (fun t ↦ by
    change (D.proj.comp L) t ∈ K; rw [hLp]
    exact (typeCCompactPhases t).property)
  have hpLc : Continuous (fun t : J → ℝ ↦ pL (Multiplicative.ofAdd t)) := hL.subtype_mk _
  have hpLp : (preimageCover D K).proj.comp pL = typeCCompactPhases := by
    apply MonoidHom.ext; intro t; apply Subtype.ext
    change (D.proj.comp L) t = symplecticCoordinateRotations t; rw [hLp]
  have hpLfull (i : J) : pL (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) =
      (preimageCover D K).z := Subtype.ext (hfull i)
  obtain ⟨gDet, hgDet, hgDetz⟩ := exists_typeC_compactDeterminantCover_equiv
    j hj hjd Δ hΔ hjfix ρSp hρSp hρd hβ e he (preimageCover D K)
    (preimage_proj_isCoveringMap D K hpD) pL hpLc hpLp hpLfull
  let χ (ε : Bool) := (symplecticCompactHalfDeterminant J ε).comp gDet.toMonoidHom
  have hχ (ε : Bool) : Continuous (χ ε) := by
    apply Continuous.comp _ gDet.continuous
    cases ε
    · exact continuous_inv.comp (continuous_subtype_val.snd)
    · exact continuous_subtype_val.snd
  have hχz (ε : Bool) : χ ε (preimageCover D K).z = -1 := by
    change symplecticCompactHalfDeterminant J ε (gDet (preimageCover D K).z) = -1
    rw [hgDetz, symplecticCompactHalfDeterminant_kernel]
  have hsq (ε : Bool) (u : D.preimage K) : (χ ε u : ℂ) ^ 2 =
      if ε then (symplecticCompactDeterminant J (pK u) : ℂ)
      else (symplecticCompactDeterminant J (pK u) : ℂ)⁻¹ := by
    change (symplecticCompactHalfDeterminant J ε (gDet u) : ℂ) ^ 2 = _
    have hs := congrArg (fun z : ℂˣ ↦ (z : ℂ)) (symplecticCompactHalfDeterminant_sq J ε (gDet u))
    cases ε <;> simpa [show (gDet u).val.1 = pK u from hgDet u] using hs
  have hgLp : (symplecticCompactDeterminantCover J).proj.comp
      (gDet.toMonoidHom.comp pL) = typeCCompactPhases :=
    MonoidHom.ext fun t ↦ (hgDet (pL t)).trans (DFunLike.congr_fun hpLp t)
  have hLQ : gDet.toMonoidHom.comp pL = symplecticCompactDeterminantCoverPhases J :=
    typeC_compactPhaseLift_unique _ (isTopologicalDoubleCover_symplecticCompactDeterminantCover J)
      (gDet.toMonoidHom.comp pL) _ (gDet.continuous.comp hpLc)
      (continuous_symplecticCompactDeterminantCoverPhases J) hgLp rfl
  have hχL (ε : Bool) (t : J → ℝ) (u : D.preimage K)
      (hu : (u : UCover) = L (Multiplicative.ofAdd t)) : (χ ε u : ℂ) =
      Complex.exp ((if ε then -1 else 1) * (∑ j, (t j : ℂ)) * Complex.I / 2) := by
    exact (congrArg (fun x ↦ (symplecticCompactHalfDeterminant J ε x : ℂ))
      ((congrArg gDet (Subtype.ext hu)).trans (DFunLike.congr_fun hLQ _))).trans
      (symplecticCompactHalfDeterminant_phases J ε t)
  let liftedPhase (i : J) (t : ℝ) := pL (Multiplicative.ofAdd (Pi.single i t))
  have hpβ (i : J) : pK ∘ liftedPhase i = typeCCompactCoordinatePhase i := by
    funext t; apply Subtype.ext; exact DFunLike.congr_fun hLp _
  have hβ₀ (i : J) : liftedPhase i 0 = 1 := by simp [liftedPhase]
  have hLiftedPhase (i : J) : ContMDiff 𝓘(ℝ, ℝ) IC ∞ (liftedPhase i) := by
    apply (contMDiff_into_pullback (V := Fin mK → ℝ)
      (preimage_proj_isCoveringMap D K hpD).isLocalHomeomorph).mpr
    refine ⟨(hL.comp (continuous_single i)).subtype_mk _, ?_⟩
    change ContMDiff 𝓘(ℝ, ℝ) IC ∞ (pK ∘ liftedPhase i); rw [hpβ i]; exact hβ i
  let dp' := LieEquiv.ofBijective (LieGroups.homLieHom (I := IC) (J := IC) pK hloc.contMDiff)
    (hloc.mfderivToContinuousLinearEquiv (by simp) (1 : D.preimage K)).bijective
  let ekℂ := (complexificationLieEquiv dp').trans e
  refine ⟨eG, hA, hK, nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hi, φ, rot, hR,
    mK, cD, hLD, ek, ekℂ, χ, fun _ ↦ rfl, hek, heki, fun ε ↦ ⟨hχ ε, hχz ε⟩, hsq, ?_, ?_⟩
  · let Sg := (symplecticCorootSigns : Multiplicative (J → ℤ) →* symplecticGroup J ℝ).range
    have hS (x : Matrix.symplecticGroup J ℝ) : x ∈ Sg ↔ x ∈ A ∧ x ∈ K := by
      rw [mem_range_symplecticCorootSigns_iff]
      exact and_congr_right fun _ ↦ (Matrix.mem_orthogonalGroup_iff (J ⊕ J) ℝ).symm
    have hM : C.preimage M₀ = D.preimage Sg := by
      ext u; exact (and_congr (hA _) (hK _)).trans (hS _).symm
    let em := MulEquiv.subgroupCongr hM
    let iS : D.preimage Sg →* D.preimage K :=
      Subgroup.inclusion (fun u hu ↦ ((hS (D.proj u)).mp hu).2)
    let jM := iS.comp em.toMonoidHom
    obtain ⟨u, hu, huSq, huGen⟩ := exists_liftedSymplecticSign_halfTurns_generate D L hLp hfull
    let v (α : a.root) := em (prescribedRootElements hR α)
    have hv (α : a.root) : (v α : UCover) = (rot α Real.pi : UCover) := rfl
    let χS (ε : Bool) := (χ ε).comp iS
    have hshape' (α : a.root) : (∃ i, v α = u i ∨ v α = (u i)⁻¹) ∨ ∃ i j, v α = u i * (u j)⁻¹ := by
      simpa only [Subtype.ext_iff, Subgroup.coe_mul, Subgroup.coe_inv, hv, hu] using hshape α
    have hdiff' (i j : J) (hij : i ≠ j) : ∃ α, v α = u i * (u j)⁻¹ := by
      simpa only [Subtype.ext_iff, Subgroup.coe_mul, Subgroup.coe_inv, hv, hu] using hdiff i j hij
    have hχu (ε : Bool) (i : J) : (χS ε (u i) : ℂ) = if ε then -Complex.I else Complex.I := by
      change (χ ε (iS (u i)) : ℂ) = _; rw [hχL ε (Pi.single i Real.pi) _ (hu i)]
      have hsum : (∑ j : J, ((Pi.single i Real.pi : J → ℝ) j : ℂ)) = (Real.pi : ℂ) := by
        rw [← Complex.ofReal_sum, Fintype.sum_pi_single']
      rw [hsum]
      cases ε
      · change Complex.exp ((1 : ℂ) * (Real.pi : ℂ) * Complex.I / 2) = Complex.I
        convert Complex.exp_pi_div_two_mul_I using 1 <;> congr 1 <;> ring
      · change Complex.exp ((-1 : ℂ) * (Real.pi : ℂ) * Complex.I / 2) = -Complex.I
        convert Complex.exp_neg_pi_div_two_mul_I using 1 <;> congr 1 <;> ring
    have hchar (δ : C.preimage M₀ →* ℂˣ) (hδ : δ (preimageCover C M₀).z = -1) :
        (∀ α, δ (prescribedRootElements hR α) ≠ -1) ↔ ∃ ε, δ = (χ ε).comp jM := by
      let δS := δ.comp em.symm.toMonoidHom
      have hδS : δS (preimageCover D Sg).z = -1 := hδ
      have h := genuine_pseudospherical_character_iff_of_halfTurns u _ huSq huGen
        v hshape' hdiff' χS hχu δS hδS
      have heq (ε : Bool) : δS = χS ε ↔ δ = (χ ε).comp jM := by
        have hcomp : ((χ ε).comp jM).comp em.symm.toMonoidHom = χS ε := by
          apply MonoidHom.ext
          intro x
          exact congrArg (fun z : D.preimage Sg ↦ χ ε (iS z)) (em.apply_symm_apply x)
        change δ.comp em.symm.toMonoidHom = χS ε ↔ δ = (χ ε).comp jM
        rw [← hcomp]
        exact MonoidHom.cancel_right em.symm.surjective
      simp only [heq] at h
      have hval (α : a.root) : δS (v α) = δ (prescribedRootElements hR α) :=
        congrArg δ (em.symm_apply_apply (prescribedRootElements hR α))
      exact (forall_congr' (fun α ↦ Iff.of_eq
        (congrArg (fun z : ℂˣ ↦ z ≠ -1) (hval α)))).symm.trans h
    have hsign : Function.Injective (fun ε ↦ (χ ε).comp jM) := by
      apply Bool.injective_iff.mpr; intro hh
      have heq := congrArg (fun f : C.preimage M₀ →* ℂˣ ↦
        (f (em.symm (u (0 : J))) : ℂ)) hh
      change (χS false (em (em.symm (u (0 : J)))) : ℂ) =
        (χS true (em (em.symm (u (0 : J)))) : ℂ) at heq
      rw [em.apply_symm_apply, hχu, hχu] at heq
      have hh' := congrArg Complex.im heq; norm_num at hh'
    have hcomm (x y : C.preimage M₀) : Commute x y :=
      Commute.of_map em.injective (commute_preimage_symplecticCorootSigns D hpD (em x) (em y))
    refine ⟨jM, fun _ ↦ rfl, hsign, ?_⟩
    intro σ
    exact genuine_pseudospherical_scalar_action_iff (preimageCover C M₀)
      (prescribedRootElements hR) hcomm (fun ε ↦ (χ ε).comp jM) hχz hchar σ.ρ
  · exact typeCMetaplecticPetiteTable_of_coordinates D hloc dp' (fun _ ↦ rfl) χ hχ hχz hsq
      liftedRotation hγ h₀ hadd hper l r hlr k hk hexp hphase hβ liftedPhase hLiftedPhase hβ₀ hpβ e he hEntry
      shortRotation hsω h0ω hω hshort

end OriginalGroup

end Langlands.RealCoveringGroups
