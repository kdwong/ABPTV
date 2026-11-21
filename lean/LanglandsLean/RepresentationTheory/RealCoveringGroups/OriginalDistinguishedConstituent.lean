import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricDistinguishedConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ChosenDistinguishedConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuinePrincipalSeries

/-!
# The distinguished constituent of the original normalized principal series

For an irreducible genuine pseudospherical representation of the covering
compact Cartan, the distinguished constituent is the irreducible subquotient
of the normalized principal series containing its compact extension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] principalSeriesLieGroup

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

private local instance originalDistinguishedConnected (G : Grp (Over S))
    [h : GeometricallyConnected G.X.hom] : GeometricallyConnected (G.X.left ↘ S) := h

/-- The chosen ordinary quotient is a genuine Harish-Chandra module for its
inherited compact and Lie actions. -/
def IsGenuineHarishChandraJointConstituent
    {G Ghat Ehat U V : Type*} [Group G] [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
    [FiniteDimensional ℝ Ehat] [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat) (K : Subgroup G) (nK : ℕ)
    [ChartedSpace (Fin nK → ℝ) (C.preimage K)]
    [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ (C.preimage K)] [CompactSpace (C.preimage K)]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {mu : Representation ℂ (C.preimage K) U} {ρ : Representation ℂ (C.preimage K) V}
    {d : (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hJ : HasDistinguishedJointTypeSubquotient mu ρ d) : Prop :=
  let J := distinguishedJointConstituent hJ
  letI := Module.restrictScalars ℝ ℂ J
  letI := IsScalarTower.restrictScalars ℝ ℂ J
  let π := algebraActionRepresentation (jointActionCompactHom ρ d) J
  IsHarishChandraModule (IG := 𝓘(ℝ, Ehat)) (IK := 𝓘(ℝ, Fin nK → ℝ))
    (C.preimage K).subtype π (jointActionModuleLieHom ρ d J) ∧
    (preimageCover C K).IsGenuine π

private theorem isGenuine_distinguishedJointConstituent
    {G Ghat g U V : Type*} [Group G] [Group Ghat] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat) (K : Subgroup G)
    {mu : Representation ℂ (C.preimage K) U} {ρ : Representation ℂ (C.preimage K) V}
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hJ : HasDistinguishedJointTypeSubquotient mu ρ d)
    (hg : (preimageCover C K).IsGenuine ρ) :
    (preimageCover C K).IsGenuine
      (algebraActionRepresentation (jointActionCompactHom ρ d) (distinguishedJointConstituent hJ)) := by
  let R := jointActionAlgebra ρ d
  let κ : C.preimage K →* R := jointActionCompactHom ρ d
  let h : HasDistinguishedTypeSubquotient (A := R) (V := V) κ mu := hJ
  have hg' : (preimageCover C K).IsGenuine (algebraActionRepresentation (A := R) κ V) := by
    rw [show algebraActionRepresentation (A := R) κ V = ρ from
      algebraActionRepresentation_jointActionCompactHom ρ d]
    exact hg
  exact isGenuine_algebraAction_subquotient (A := R) (V := V) C K κ hg'
    h.numerator h.denominator

private theorem exists_distinguishedConstituent_quotientMap
    {K U A V : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V] [Module A V]
    [IsScalarTower ℂ A V] {κ : K →* A} {τ : Representation ℂ K U}
    (h : HasDistinguishedTypeSubquotient (V := V) κ τ) :
    ∃ q : h.numerator →ₗ[A] h.constituent, Function.Surjective q := by
  exact ⟨h.denominator.mkQ, h.denominator.mkQ_surjective⟩

set_option maxHeartbeats 1900000 in
private theorem normalized_distinguished_isGenuineHarishChandra
    {G Ghat Ehat A W : Type*} [Group G] [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
    [FiniteDimensional ℝ Ehat] [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    [IsTopologicalGroup Ghat] [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat) (B K M : Subgroup G) (nK : ℕ)
    [ChartedSpace (Fin nK → ℝ) (C.preimage K)]
    [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ (C.preimage K)] [CompactSpace (C.preimage K)]
    (m : C.preimage B →* C.preimage M) (loghat : C.preimage B →* Multiplicative A)
    (δ : Representation ℂ (C.preimage M) W) (positiveRoots : Finset (A →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ)
    (hi : ContMDiff 𝓘(ℝ, Fin nK → ℝ) 𝓘(ℝ, Ehat) ∞ (C.preimage K).subtype)
    (hBK : ∀ x : Ghat, ∃ (b : C.preimage B) (k : C.preimage K), (b : Ghat) * (k : Ghat) = x)
    (mu : Representation ℂ (C.preimage K) W) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat) (C.preimage B) (C.preimage K)
      m loghat δ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let ρ := P.toRepresentation
    let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat) (C.preimage B) (C.preimage K)
      m loghat δ positiveRoots ν
    (preimageCover C K).IsGenuine ρ →
    ∀ hJ : HasDistinguishedJointTypeSubquotient mu ρ d,
      IsGenuineHarishChandraJointConstituent C K nK hJ := by
  intro P instP ρ d hPg hJ
  let V := ↥P.toSubmodule
  let R : Subalgebra ℂ (Module.End ℂ V) := jointActionAlgebra ρ d
  let : Module R V := Subalgebra.moduleLeft R
  let : IsScalarTower ℂ R V := ⟨fun _ _ _ ↦ rfl⟩
  let κ : C.preimage K →* R := jointActionCompactHom ρ d
  let h : HasDistinguishedTypeSubquotient (A := R) (V := V) κ mu := hJ
  let U := h.numerator
  letI : AddCommGroup U := @Submodule.addCommGroup R V inferInstance instP
    (Subalgebra.moduleLeft R) U
  let J := h.constituent
  let := Module.restrictScalars ℝ ℂ U
  let := IsScalarTower.restrictScalars ℝ ℂ U
  let := Module.restrictScalars ℝ ℂ J
  let := IsScalarTower.restrictScalars ℝ ℂ J
  let : IsSimpleModule R J := h.constituent_isSimple
  obtain ⟨q, hq⟩ := exists_distinguishedConstituent_quotientMap
    (A := R) (V := V) (κ := κ) (τ := mu) h
  unfold IsGenuineHarishChandraJointConstituent
  dsimp only
  constructor
  · exact normalizedPrincipalSeries_simpleSubquotient_isHarishChandraModule («S» := U) (Q := J)
      𝓘(ℝ, Ehat) (C.preimage B) (C.preimage K) 𝓘(ℝ, Fin nK → ℝ)
      m loghat δ positiveRoots ν hi hBK U.subtype Subtype.val_injective q hq
  · exact isGenuine_distinguishedJointConstituent (V := V) C K
      (mu := mu) (ρ := ρ) (d := d) hJ hPg

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6500000 in
/-- The original normalized induction has the compact extension with
multiplicity one and has its distinguished genuine Harish-Chandra constituent,
for every irreducible genuine pseudospherical inducing type and complex parameter. -/
def HasOriginalDistinguishedConstituent
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (B : Subobject G) (θ : MulAut (pt ⟶ G.X))
    (Ehat Ghat : Type*) [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
    [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [ConnectedSpace Ghat]
    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) Ghat) : Prop :=
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ Q
    let Khat := C.preimage K
    let Qhat := C.preimage Q
    let Mhat := C.preimage M
    ∃ (T : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
      (hSplit : IsSplitTorus ℝ (T : Grp (Over S))),
      T ≤ B ∧ borelThetaIntersection θ Q = subgroupSchemePoints G T pt ∧
      let A := (T : Grp (Over S))
      let Balg := (B : Grp (Over S))
      let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
      let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
      let : Smooth A.X.hom := hSplit.smooth
      ∃ (nB : ℕ) (cB : ChartedSpace (Fin nB → ℝ) Q),
        let := cB
        ∃ (hLB : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ Q),
          let := hLB
          ∃ (a : LieSubalgebra ℝ (Tangent G)) (ha : a.IsCartanSubalgebra),
            let := ha
            ∃ (eT : Tangent A ≃ₗ[ℝ] a) (H : a),
              (let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                  ((yonedaGrp.map T.arrow).app (op pt)).hom
                ∀ X : Tangent A, (eT X : Tangent G) =
                  LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j X) ∧
              (∀ α : a.root, α.1 H ≠ 0) ∧
              (mfderiv 𝓘(ℝ, Fin nB → ℝ) (Chart G) Q.subtype 1).toLinearMap.range =
                a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
                  (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ∧
              let cT := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
              let positiveRoots := @Finset.image a.root (Model A →ₗ[ℝ] ℝ) (Classical.decEq _)
                (fun α ↦ (Weight.toLinear ℝ a (Tangent G) α.1).comp
                  (cT.toLinearEquiv.symm.trans eT).toLinearMap)
                (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H))
              ∃ (s : A ⟶ Balg) (p : Balg ⟶ A),
                s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
                ∃ (m₀ : Q →* M) (log₀ : Q →* Multiplicative (Model A)),
                  (let i : (pt ⟶ Balg.X) →* (pt ⟶ G.X) :=
                      ((yonedaGrp.map B.arrow).app (op pt)).hom
                    let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                      ((yonedaGrp.map T.arrow).app (op pt)).hom
                    ∀ x : pt ⟶ Balg.X,
                      (m₀ (i.rangeRestrict x) : pt ⟶ G.X) *
                        j (lieGroupExp (I := Chart A)
                          (cT.symm (log₀ (i.rangeRestrict x)).toAdd)) = j (x ≫ p.hom.hom)) ∧
                  ∃ m : Qhat →* Mhat,
                    (∀ x, C.proj.subgroupComap M (m x) = m₀ (C.proj.subgroupComap Q x)) ∧
                    (∀ x : Mhat, m (Subgroup.inclusion (Subgroup.comap_mono
                      ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)) x) = x) ∧
                    ∃ (nA nK : ℕ)
                      (cA : ChartedSpace (Fin nA → ℝ) (borelThetaIntersection θ Q))
                      (cK : ChartedSpace (Fin nK → ℝ) Khat),
                      let := cA
                      let := cK
                      let IA := 𝓘(ℝ, Fin nA → ℝ)
                      let IK := 𝓘(ℝ, Fin nK → ℝ)
                      ∃ (hLA : LieGroup IA ∞ (borelThetaIntersection θ Q))
                        (hLK : LieGroup IK ∞ Khat) (hcompact : CompactSpace Khat),
                        let := hLA
                        let := hLK
                        let := hcompact
                        ∃ (aR : LieSubalgebra ℝ (Tangent G)) (haR : aR.IsCartanSubalgebra)
                          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
                          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
                          let := haR
                          ∃ (φ : aR.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
                            (rot : aR.root → ℝ → Khat)
                            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
                              C Q K M θ hs hsi aR φ rot),
                            ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
                              [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
                              (δ : Representation ℂ Mhat W),
                              IsPseudosphericalMType hR δ → (preimageCover C M).IsGenuine δ →
                              ∃! mu : Representation ℂ Khat W,
                                (∃ hmu : IsSmoothFiniteRepresentation (I := IK) inferInstance mu,
                                  mu.comp (coveredCartanInclusion hR) = δ ∧
                                  Representation.IsIrreducible mu ∧
                                  HasRepresentationLevelAtMost inferInstance mu hmu
                                    (compactRootVectors hR) (1 / 2) ∧
                                  (preimageCover C K).IsGenuine mu) ∧
                                ∀ ν : Model A →ₗ[ℝ] ℂ,
                                  let loghat := log₀.comp (C.proj.subgroupComap Q)
                                  let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat)
                                    Qhat Khat m loghat δ positiveRoots ν
                                  let : AddCommGroup P.toSubmodule :=
                                    Submodule.addCommGroup (R := ℂ) P.toSubmodule
                                  let ρ := P.toRepresentation
                                  let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat)
                                    Qhat Khat m loghat δ positiveRoots ν
                                  Module.finrank ℂ (mu.IntertwiningMap ρ) = 1 ∧
                                    ∃ hJ : HasDistinguishedJointTypeSubquotient mu ρ d,
                                      IsGenuineHarishChandraJointConstituent C K nK hJ

set_option cleanup.letToHave false in
set_option Elab.async false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6500000 in
/-- ABPTV Definition 5.5 for the prescribed real Borel and connected double
cover. The original compact extension occurs with multiplicity one in the
normalized principal series, and the distinguished joint subquotient exists.
The normalization uses the positive roots of the prescribed Borel.

Blueprint: unitary_shimura.original_distinguished_constituent
-/
theorem exists_original_distinguished_constituent
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (Ehat Ghat : Type*) [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
    [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [ConnectedSpace Ghat]
    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) Ghat)
    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := Chart G) C) :
    HasOriginalDistinguishedConstituent G B θ Ehat Ghat C := by
  classical
  let Q := subgroupSchemePoints G B pt
  let K := cartanFixedSubgroup θ
  let M := compactCartanIntersection θ Q
  let Khat := C.preimage K
  let Qhat := C.preimage Q
  let Mhat := C.preimage M
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  let : IsAlgebraicGroup G.X.left S :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  let : IsTopologicalGroup Ghat := topologicalGroup_of_lieGroup 𝓘(ℝ, Ehat) ∞
  have hGobj : Grp.mk (G.X.left.asOver S) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G :=
    hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  have hTdata :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B hB ϑ hϑ θ hreal hc
  refine Exists.elim hTdata ?_
  intro T hTdata
  rcases hTdata with ⟨hT, hSplit, hTB, hstable⟩
  have hA : borelThetaIntersection θ Q = subgroupSchemePoints G T pt :=
    borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B hT hSplit hB hTB ϑ hϑ θ hreal hc hstable
  let A := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  have hExtData :=
    exists_pseudospherical_extension_of_geometricallyAlmostSimple
      G T hT hSplit ϑ hϑ θ hreal Q hA hc C hC.1 hsimple
  rcases hExtData with ⟨nA, nK, cA, cK, hLA, hLK, hcompact, aR, haR, hs, hsi, φ, rot, hR, hext, _⟩
  have hGeometry :=
    exists_original_geometric_distinguishedPrincipalSeries_with_positiveRoots
      G T B hT hSplit hB hTB ϑ hϑ θ hreal hc hA
  rcases hGeometry with ⟨nK₀, cK₀, hLK₀, nB, cB, hLB, a, ha, eT, H, heT, hreg, hdiff,
    s, p, hsB, hsp, m₀, log₀, hmc, hlogs, hfactor, hret, b, k, hbs, hks, hbk, hcovered⟩
  let := cK₀
  let := hLK₀
  let := cB
  let := hLB
  let := ha
  let cKhat₀ := coverPreimageChartedSpace (V := Fin nK₀ → ℝ) C K hC.1
  let := cKhat₀
  let hLKhat₀ := coverPreimage_lieGroup (V := Fin nK₀ → ℝ) C K hC.1
  let := hLKhat₀
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcompact
  let := haR
  have hCoverData := hcovered Ehat Ghat C hC
  rcases hCoverData with ⟨m, hm, hmret, hcomm, bhat, khat, hbhat, hkhat, hprod, hseries⟩
  unfold HasOriginalDistinguishedConstituent
  refine ⟨T, hT, hSplit, hTB, hA, nB, cB, hLB, a, ha, eT, H, heT, hreg, hdiff, ?_⟩
  intro cT positiveRoots
  refine ⟨s, p, hsB, hsp, m₀, log₀, hfactor, m, hcomm, hmret,
    nA, nK, cA, cK, hLA, hLK, hcompact, aR, haR, hs, hsi, φ, rot, hR, ?_⟩
  intro W _ _ _ _ _ δ hδ hg
  have hMu := hext W inferInstance δ hδ
  rcases hMu with ⟨mu, ⟨hmu, hres, hirr, hlevel⟩, huniq⟩
  have hgmu : (preimageCover C K).IsGenuine mu := by
    intro v
    have h := DFunLike.congr_fun (DFunLike.congr_fun hres (preimageCover C M).z) v
    exact h.trans (hg v)
  refine ⟨mu, ⟨⟨hmu, hres, hirr, hlevel, hgmu⟩, ?_⟩, ?_⟩
  · have hid : ContMDiff 𝓘(ℝ, Fin nK₀ → ℝ) 𝓘(ℝ, Fin nK → ℝ) ∞ (id : Khat → Khat) :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom (MonoidHom.id Khat) continuous_id
    have hmu₀ (v : W) : ContMDiff 𝓘(ℝ, Fin nK₀ → ℝ) 𝓘(ℝ, W) ∞
        (fun x : Khat ↦ mu x v) :=
      ((isSmoothFiniteRepresentation_iff_contMDiff _ mu (LinearEquiv.refl ℂ W)).mp hmu v).comp hid
    let : Representation.IsIrreducible δ := hδ.1
    intro ν loghat P instP ρ d
    have hSeries := hseries W δ mu hmu₀ hres positiveRoots ν
    rcases hSeries with ⟨_, _, hmult, hJ⟩
    refine ⟨hmult, hJ, ?_⟩
    have hi : ContMDiff 𝓘(ℝ, Fin nK → ℝ) 𝓘(ℝ, Ehat) ∞ (Khat.subtype : Khat → Ghat) :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom Khat.subtype continuous_subtype_val
    have hBK (x : Ghat) : ∃ (b : Qhat) (k : Khat), (b : Ghat) * (k : Ghat) = x :=
      ⟨bhat x, khat x, hprod x⟩
    have hPg : (preimageCover C K).IsGenuine P.toRepresentation :=
      isGenuine_normalizedPrincipalSeries 𝓘(ℝ, Ehat) C Q K M
        ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)
        m hmret log₀ δ hg positiveRoots ν
    exact normalized_distinguished_isGenuineHarishChandra
      C Q K M nK m loghat δ positiveRoots ν hi hBK mu hPg hJ
  · rintro mu' ⟨⟨hmu', hres', hirr', hlevel', _⟩, _⟩
    exact huniq mu' ⟨hmu', hres', hirr', hlevel'⟩

end Langlands.RealCoveringGroups
