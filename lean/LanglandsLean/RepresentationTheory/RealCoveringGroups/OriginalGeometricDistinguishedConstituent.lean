import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRelations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorGroupHom
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelKernelProductFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelClosedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity

/-!
# Distinguished constituents for the original geometric principal series

The original geometric split torus, Borel and Cartan involution supply
smooth Iwasawa factors and the finite Cartan component maps. Their lifts
apply to arbitrary irreducible finite-dimensional types on the covering
Cartan, including genuine types. Only their smooth compact extensions
remain supplied. The Borel-intersection comparison is retained explicitly.

`Multiplicative (Model A)` denotes the additive original split-torus
logarithm written as a group homomorphism. The parameter and positive
roots use these same original split-torus tangent coordinates on the cover.

Home node: `unitary_shimura.original_distinguished_principal_series`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Topology
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator TensorProduct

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
local notation "SL₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)


set_option cleanup.letToHave false in
set_option Elab.async false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The geometric inducing data together with the positive-root decomposition
of the given Borel in the actual split-torus differential coordinates. -/
theorem exists_original_geometric_distinguishedPrincipalSeries_with_positiveRoots
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (T B : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B) (hTB : T ≤ B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ (subgroupSchemePoints G B pt) =
      subgroupSchemePoints G T pt) :
    let A := (T : Grp (Over S))
    let Balg := (B : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ Q
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∃ (nK : ℕ) (cK : ChartedSpace (Fin nK → ℝ) K),
      let := cK
      ∃ hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ K,
        let := hLK
        ∃ (nB : ℕ) (cB : ChartedSpace (Fin nB → ℝ) Q),
          let := cB
          ∃ hLB : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ Q,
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
                ∃ (s : A ⟶ Balg) (p : Balg ⟶ A),
                  s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
                  ∃ (m : Q →* M) (logA : Q →* Multiplicative (Model A)),
                    Continuous m ∧
                    ContMDiff 𝓘(ℝ, Fin nB → ℝ) 𝓘(ℝ, Model A) ∞
                      (fun x : Q ↦ (logA x).toAdd) ∧
                    (let i : (pt ⟶ Balg.X) →* (pt ⟶ G.X) :=
                        ((yonedaGrp.map B.arrow).app (op pt)).hom
                      let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                        ((yonedaGrp.map T.arrow).app (op pt)).hom
                      let cT := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
                      ∀ x : pt ⟶ Balg.X,
                        (m (i.rangeRestrict x) : pt ⟶ G.X) *
                          j (lieGroupExp (I := Chart A)
                            (cT.symm (logA (i.rangeRestrict x)).toAdd)) = j (x ≫ p.hom.hom)) ∧
                    (∀ x : M, m (Subgroup.inclusion
                      ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) x) = x) ∧
                    ∃ (b : (pt ⟶ G.X) → Q) (k : (pt ⟶ G.X) → K),
                      ContMDiff (Chart G) 𝓘(ℝ, Fin nB → ℝ) ∞ b ∧
                      ContMDiff (Chart G) 𝓘(ℝ, Fin nK → ℝ) ∞ k ∧
                      (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1) ∧
                      ∀ (Ehat Ghat : Type*) [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
                        [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
                        [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]
                        [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
                        (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) Ghat)
                        (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := Chart G) C),
                        let cQhat := coverPreimageChartedSpace (V := Fin nB → ℝ) C Q hC.1
                        let cKhat := coverPreimageChartedSpace (V := Fin nK → ℝ) C K hC.1
                        let := cQhat
                        let := cKhat
                        ∃ mhat : C.preimage Q →* C.preimage M,
                          Continuous mhat ∧
                          (∀ x : C.preimage M, mhat (Subgroup.inclusion
                            (Subgroup.comap_mono
                              ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)) x) = x) ∧
                          (∀ x, C.proj.subgroupComap M (mhat x) = m (C.proj.subgroupComap Q x)) ∧
                          ∃ (bhat : Ghat → C.preimage Q) (khat : Ghat → C.preimage K),
                            ContMDiff 𝓘(ℝ, Ehat) 𝓘(ℝ, Fin nB → ℝ) ∞ bhat ∧
                            ContMDiff 𝓘(ℝ, Ehat) 𝓘(ℝ, Fin nK → ℝ) ∞ khat ∧
                            (∀ g, (bhat g : Ghat) * (khat g : Ghat) = g) ∧
                            ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
                              [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
                              (δ : Representation ℂ (C.preimage M) W) [Representation.IsIrreducible δ]
                              (μK : Representation ℂ (C.preimage K) W),
                              (∀ v : W, ContMDiff 𝓘(ℝ, Fin nK → ℝ) 𝓘(ℝ, W) ∞
                                (fun x : C.preimage K ↦ μK x v)) →
                              μK.comp (Subgroup.inclusion (Subgroup.comap_mono
                                ((compactCartanIntersection_eq θ Q).le.trans inf_le_right))) = δ →
                              ∀ (positiveRoots : Finset (Model A →ₗ[ℝ] ℝ)) (ν : Model A →ₗ[ℝ] ℂ),
                                let loghat := logA.comp (C.proj.subgroupComap Q)
                                let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat)
                                  (C.preimage Q) (C.preimage K) mhat loghat δ positiveRoots ν
                                let : AddCommGroup P.toSubmodule :=
                                  Submodule.addCommGroup (R := ℂ) P.toSubmodule
                                IsSmoothLocallyFinite (I := 𝓘(ℝ, Fin nK → ℝ)) P.toRepresentation ∧
                                  IsAdmissible (I := 𝓘(ℝ, Fin nK → ℝ)) P.toRepresentation ∧
                                  Module.finrank ℂ
                                    (Representation.IntertwiningMap μK P.toRepresentation) = 1 ∧
                                  HasDistinguishedJointTypeSubquotient μK P.toRepresentation
                                    (normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat)
                                      (C.preimage Q) (C.preimage K) mhat loghat δ positiveRoots ν) := by
  classical
  intro A C₀ Q K M
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  have hBclosed := isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C₀.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : Smooth C₀.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let : GeometricallyConnected C₀.X.hom :=
    (smooth_geometricallyConnected_of_geometricBorel G B hB).2
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  let : IsAlgebraicGroup G.X.left S := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ (Model G)
  obtain ⟨nK, cK, hLK, hcompact, hs, hi, hK, a, hCartan, htri, eT,
      heT, ha, hab, φ, rot, f, χ, coroot, hφ, hrot, hf, hdf, hχ, hχall, hdχ, hcoroot, hdc⟩ :=
    exists_original_splitLinear_root_data G T θ hT hSplit ϑ hϑ hreal hc Q hA
  let := cK
  let := hLK
  let := hcompact
  let := hCartan
  let := htri
  obtain ⟨nB, cB, hLB, _, _⟩ :=
    exists_lieGroup_subgroupSchemeRealPoints G B hBclosed inferInstance
  let := cB
  let := hLB
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  have hrange : (LieGroups.homLieDifferential
      (I := Chart A) (J := Chart G) j).toLinearMap.range = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      exact (heT Y) ▸ (eT Y).property
    · intro hX
      obtain ⟨Y, hY⟩ := eT.surjective ⟨X, hX⟩
      exact ⟨Y, (heT Y).symm.trans (congrArg Subtype.val hY)⟩
  have hfn (α : a.root) : f α ≠ 1 := by
    intro hz
    apply (hφ α).2.1
    apply LieHom.ext
    intro Y
    obtain ⟨X, rfl⟩ := sl2TangentLieEquiv.surjective Y
    have hd := hdf α X
    rw [hz] at hd
    change mfderiv I₂ (Chart G) (fun _ : SL₂ ↦ (1 : pt ⟶ G.X)) 1 X = _ at hd
    rw [mfderiv_const] at hd
    exact hd.symm
  have hE (α : a.root) : φ α sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace (Tangent G) _ (hφ α).2.2.2.1
  have hF (α : a.root) : φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ)) :=
    mem_rootSpace_sl2F_of_involution a (mulAutDifferential θ hs hi) ha (α.1 : a → ℝ)
      (φ α) (hφ α).2.2.2.1 (hφ α).2.2.2.2.2
  obtain ⟨_, _, _, _, hrad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hreal hc
  let : HasCentralRadical ℝ (Tangent G) := hrad
  obtain ⟨H, hreg, s, p, hsB, hsp, m, logA, hmc, hlogs, hfactor, hmcomp,
      hcomp, hBi, hQimage, hret, hcontract, hsim, hlocal, b, k,
      hbs, hks, hbk, honK⟩ :=
    exists_geometricBorel_smooth_product_factors_with_kernel_topology
      (EB := Fin nB → ℝ) (EK := Fin nK → ℝ) B T hB hBclosed hT.1 hSplit hTB
      a hrange f φ hf hfn (fun α X ↦ hdf α X) hE hF ϑ hϑ θ hreal hc hA
  obtain ⟨hfinite, hsquare⟩ :=
    compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit θ Q hA
  let : Finite M := hfinite
  let : SimplyConnectedSpace m.ker := hsim
  let : LocallyPathConnectedSpace m.ker := hlocal
  have hM : M = Q ⊓ K := compactCartanIntersection_eq θ Q
  have hlogM := monoidHom_comp_inclusion_eq_one_of_sq_eq_one
    (G := (pt ⟶ G.X)) (V := Model A) Q M
    (hM.le.trans inf_le_left) hsquare logA
  refine ⟨nK, cK, hLK, nB, cB, hLB, a, hCartan, eT, H, heT, hreg, hQimage,
    s, p, hsB, hsp, m, logA,
    hmc, hlogs, hfactor, hret,
    b, k, hbs, hks, (fun g ↦ ⟨(hbk g).1, (hbk g).2.1⟩), ?_⟩
  intro Ehat Ghat _ _ _ _ _ _ _ _ _ C hC
  obtain ⟨mhat, hmhat, hfix, hcomm, bhat, khat, hbhat, hkhat, hprod, hfamily⟩ :=
    exists_covering_distinguishedPrincipalSeries_of_cartan_factors C hC Q K M hM
      m logA hmc hlogs hret hlogM b k (fun g ↦ (hbk g).1) hbs hks
      (fun g ↦ (hbk g).2.1)
  exact ⟨mhat, hmhat, hfix, hcomm, bhat, khat, hbhat, hkhat, hprod, hfamily⟩

set_option cleanup.letToHave false in
set_option Elab.async false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The original geometric Borel and split Cartan give the original
normalized principal series on every smooth double cover for any
irreducible finite-dimensional inducing type with its supplied smooth
compact extension. Smooth local finiteness, admissibility, multiplicity
one and the distinguished simple subquotient are conclusions. The
Borel-intersection equality remains an explicit geometric comparison.

Blueprint: unitary_shimura.original_distinguished_principal_series
-/
theorem exists_original_geometric_distinguishedPrincipalSeries
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (T B : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B) (hTB : T ≤ B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ (subgroupSchemePoints G B pt) =
      subgroupSchemePoints G T pt) :
    let A := (T : Grp (Over S))
    let Balg := (B : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ Q
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∃ (nK : ℕ) (cK : ChartedSpace (Fin nK → ℝ) K),
      let := cK
      ∃ hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ K,
        let := hLK
        ∃ (nB : ℕ) (cB : ChartedSpace (Fin nB → ℝ) Q),
          let := cB
          ∃ hLB : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ Q,
            let := hLB
            ∃ (s : A ⟶ Balg) (p : Balg ⟶ A),
              s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
              ∃ (m : Q →* M) (logA : Q →* Multiplicative (Model A)),
                Continuous m ∧
                ContMDiff 𝓘(ℝ, Fin nB → ℝ) 𝓘(ℝ, Model A) ∞
                  (fun x : Q ↦ (logA x).toAdd) ∧
                (let i : (pt ⟶ Balg.X) →* (pt ⟶ G.X) :=
                    ((yonedaGrp.map B.arrow).app (op pt)).hom
                  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                    ((yonedaGrp.map T.arrow).app (op pt)).hom
                  let cT := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
                  ∀ x : pt ⟶ Balg.X,
                    (m (i.rangeRestrict x) : pt ⟶ G.X) *
                      j (lieGroupExp (I := Chart A)
                        (cT.symm (logA (i.rangeRestrict x)).toAdd)) = j (x ≫ p.hom.hom)) ∧
                (∀ x : M, m (Subgroup.inclusion
                  ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) x) = x) ∧
                ∃ (b : (pt ⟶ G.X) → Q) (k : (pt ⟶ G.X) → K),
                  ContMDiff (Chart G) 𝓘(ℝ, Fin nB → ℝ) ∞ b ∧
                  ContMDiff (Chart G) 𝓘(ℝ, Fin nK → ℝ) ∞ k ∧
                  (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1) ∧
                  ∀ (Ehat Ghat : Type*) [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
                    [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
                    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]
                    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
                    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) Ghat)
                    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := Chart G) C),
                    let cQhat := coverPreimageChartedSpace (V := Fin nB → ℝ) C Q hC.1
                    let cKhat := coverPreimageChartedSpace (V := Fin nK → ℝ) C K hC.1
                    let := cQhat
                    let := cKhat
                    ∃ mhat : C.preimage Q →* C.preimage M,
                      Continuous mhat ∧
                      (∀ x : C.preimage M, mhat (Subgroup.inclusion
                        (Subgroup.comap_mono
                          ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)) x) = x) ∧
                      (∀ x, C.proj.subgroupComap M (mhat x) = m (C.proj.subgroupComap Q x)) ∧
                      ∃ (bhat : Ghat → C.preimage Q) (khat : Ghat → C.preimage K),
                        ContMDiff 𝓘(ℝ, Ehat) 𝓘(ℝ, Fin nB → ℝ) ∞ bhat ∧
                        ContMDiff 𝓘(ℝ, Ehat) 𝓘(ℝ, Fin nK → ℝ) ∞ khat ∧
                        (∀ g, (bhat g : Ghat) * (khat g : Ghat) = g) ∧
                        ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
                          [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
                          (δ : Representation ℂ (C.preimage M) W) [Representation.IsIrreducible δ]
                          (μK : Representation ℂ (C.preimage K) W),
                          (∀ v : W, ContMDiff 𝓘(ℝ, Fin nK → ℝ) 𝓘(ℝ, W) ∞
                            (fun x : C.preimage K ↦ μK x v)) →
                          μK.comp (Subgroup.inclusion (Subgroup.comap_mono
                            ((compactCartanIntersection_eq θ Q).le.trans inf_le_right))) = δ →
                          ∀ (positiveRoots : Finset (Model A →ₗ[ℝ] ℝ)) (ν : Model A →ₗ[ℝ] ℂ),
                            let loghat := logA.comp (C.proj.subgroupComap Q)
                            let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat)
                              (C.preimage Q) (C.preimage K) mhat loghat δ positiveRoots ν
                            let : AddCommGroup P.toSubmodule :=
                              Submodule.addCommGroup (R := ℂ) P.toSubmodule
                            IsSmoothLocallyFinite (I := 𝓘(ℝ, Fin nK → ℝ)) P.toRepresentation ∧
                              IsAdmissible (I := 𝓘(ℝ, Fin nK → ℝ)) P.toRepresentation ∧
                              Module.finrank ℂ
                                (Representation.IntertwiningMap μK P.toRepresentation) = 1 ∧
                              HasDistinguishedJointTypeSubquotient μK P.toRepresentation
                                (normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat)
                                  (C.preimage Q) (C.preimage K) mhat loghat δ positiveRoots ν) := by
  intro A Balg Q K M
  obtain ⟨nK, cK, hLK, nB, cB, hLB, a, ha, eT, H, heT, hreg, hdiff, hdata⟩ :=
    exists_original_geometric_distinguishedPrincipalSeries_with_positiveRoots
      G T B hT hSplit hB hTB ϑ hϑ θ hreal hc hA
  exact ⟨nK, cK, hLK, nB, cB, hLB, hdata⟩

end Langlands.RealCoveringGroups
