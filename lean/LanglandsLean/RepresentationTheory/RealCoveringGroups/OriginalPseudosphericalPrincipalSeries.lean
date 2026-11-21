import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalSeriesFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricDistinguishedConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraProjection
import Mathlib.RingTheory.FiniteLength

/-!
# The original distinguished pseudospherical constituent

This is the principal Definition 5.5 draft, rather than a theorem with a
supplied compact extension. The original pseudospherical extension is
constructed, the original induced module has finite generation and finite
length, and its unique compact-type constituent is an irreducible genuine
Harish-Chandra module. The actual opposite PBW character is constructed
with the normalized plus-rho shift, and fixed-character uniqueness is
stated on actual compact/Lie module representatives. These are unfinished
proof obligations, not extra hypotheses. The separate Langlands sentence
and the source's principal-series class wording remain distinct below.

`Multiplicative (Model A)` writes the additive original torus tangent
coordinates as the target of the original split logarithm. The quotient
of successive joint-action submodules is the ordinary composition factor.
Real scalars on an algebraic quotient are the canonical restriction of its
existing complex scalars along ℝ → ℂ; the ambient normed spaces are unchanged.

Home node: `unitary_shimura.distinguished_factor`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Topology LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

private theorem isGenuine_compactExtension_of_restriction
    {G E W : Type*} [Group G] [Group E] [AddCommGroup W] [Module ℂ W]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (M K : Subgroup G) (hMK : M ≤ K)
    (δ : Representation ℂ (C.preimage M) W) (μ : Representation ℂ (C.preimage K) W)
    (hres : μ.comp (Subgroup.inclusion (Subgroup.comap_mono hMK)) = δ)
    (hδ : (preimageCover C M).IsGenuine δ) : (preimageCover C K).IsGenuine μ := by
  intro v
  have h := DFunLike.congr_fun (DFunLike.congr_fun hres (preimageCover C M).z) v
  exact h.trans (hδ v)

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9000000 in
/-- Definition 5.5 at every original complex parameter. The actual unique
pseudospherical compact extension is constructed from the original Cartan
type, not supplied. The same normalized original inducing maps have
finitely generated Lie action and finite joint-action length. The
compact type has multiplicity one, selects a unique simple subquotient,
and selects exactly one factor in every composition series. Every simple
subquotient containing it is a genuine Harish-Chandra module.

The original covering Cartan and opposite PBW projection are conclusions.
For every ν, the Cartan character is specified by ν+ρ on actual real
Cartan generators and χν is its enveloping evaluation composed with that
projection. Every actual irreducible genuine Harish-Chandra module with
χν containing μ is compact/Lie jointly isomorphic to the actual selected
quotient. The I-versus-J interpretation of Proposition 5.6(3) and the
separate Langlands comparison are not silently identified with this
fixed-character uniqueness statement.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_original_distinguished_pseudospherical_constituent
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
      ∃ (nA nK nB : ℕ) (cA : ChartedSpace (Fin nA → ℝ) (borelThetaIntersection θ Q))
        (cK : ChartedSpace (Fin nK → ℝ) Khat) (cB : ChartedSpace (Fin nB → ℝ) Qhat),
        let := cA
        let := cK
        let := cB
        let IA := 𝓘(ℝ, Fin nA → ℝ)
        let IK := 𝓘(ℝ, Fin nK → ℝ)
        let IB := 𝓘(ℝ, Fin nB → ℝ)
        ∃ (hLA : LieGroup IA ∞ (borelThetaIntersection θ Q))
          (hLK : LieGroup IK ∞ Khat) (hLB : LieGroup IB ∞ Qhat)
          (hcompact : CompactSpace Khat),
          let := hLA
          let := hLK
          let := hLB
          let := hcompact
          ∃ (a : LieSubalgebra ℝ (Tangent G)) (ha : a.IsCartanSubalgebra)
            (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
            (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
            let := ha
            ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
              (rot : a.root → ℝ → Khat)
              (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
                C Q K M θ hs hsi a φ rot),
              let := hR.2.2.2.2.1
              ∃ (eT : Tangent A ≃ₗ[ℝ] a) (H : a),
                (let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                    ((yonedaGrp.map T.arrow).app (op pt)).hom
                  ∀ X : Tangent A, (eT X : Tangent G) =
                    LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j X) ∧
                (∀ α : a.root, α.1 H ≠ 0) ∧
                (LieGroups.homLieDifferential (I := IB) (J := Chart G)
                  (C.proj.comp Qhat.subtype)).toLinearMap.range =
                    a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
                      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ∧
                let cT := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
                let positiveRoots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
                  (fun α ↦ (Weight.toLinear ℝ a (Tangent G) α.1).comp
                    (cT.symm.trans eT).toLinearMap)
                ∃ (s : A ⟶ Balg) (p : Balg ⟶ A),
                  s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
                  ∃ (m₀ : Q →* M) (log₀ : Q →* Multiplicative (Model A)),
                    (let i : (pt ⟶ Balg.X) →* (pt ⟶ G.X) :=
                        ((yonedaGrp.map B.arrow).app (op pt)).hom
                      let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                        ((yonedaGrp.map T.arrow).app (op pt)).hom
                      let cT := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
                      ∀ x : pt ⟶ Balg.X,
                        (m₀ (i.rangeRestrict x) : pt ⟶ G.X) *
                          j (lieGroupExp (I := Chart A)
                            (cT.symm (log₀ (i.rangeRestrict x)).toAdd)) = j (x ≫ p.hom.hom)) ∧
                    ∃ (m : Qhat →* Mhat) (logA : Qhat →* Multiplicative (Model A)),
                      logA = log₀.comp (C.proj.subgroupComap Q) ∧
                      (∀ x, C.proj.subgroupComap M (m x) = m₀ (C.proj.subgroupComap Q x)) ∧
                      Continuous m ∧ ContMDiff IB 𝓘(ℝ, Model A) ∞
                        (fun x : Qhat ↦ (logA x).toAdd) ∧
                      (∀ x : Mhat, m (Subgroup.inclusion (Subgroup.comap_mono
                        ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)) x) = x) ∧
                      ∃ (b : Ghat → Qhat) (k : Ghat → Khat),
                        ContMDiff 𝓘(ℝ, Ehat) IB ∞ b ∧ ContMDiff 𝓘(ℝ, Ehat) IK ∞ k ∧
                        (∀ x, (b x : Ghat) * (k x : Ghat) = x) ∧
                        let dq := LieGroups.homLieHom (I := 𝓘(ℝ, Ehat))
                          (J := Chart G) C.proj hC.2
                        let ahat := a.comap dq
                        let gℂ := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat
                        let h := complexifiedLieSubalgebra ahat
                        ∃ (eA : ahat ≃ₗ[ℝ] Model A) (hCartan : h.IsCartanSubalgebra),
                          let := hCartan
                          ∃ (Hreal : ahat) (Hℂ : h),
                            (∀ X : ahat, dq (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
                              (eT (cT.symm (eA X)) : Tangent G)) ∧
                            dq (Hreal : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) = (H : Tangent G) ∧
                            (Hℂ : gℂ) = 1 ⊗ₜ[ℝ] (Hreal : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) ∧
                            (∀ α : h.root, (α.1 Hℂ).re ≠ 0) ∧
                            let U := UniversalEnvelopingAlgebra ℂ gℂ
                            let Uh := UniversalEnvelopingAlgebra ℂ h
                            let ih : Uh →ₐ[ℂ] U := UniversalEnvelopingAlgebra.lift ℂ
                              ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
                            let positiveLeft := Submodule.span ℂ {u : U |
                              ∃ (X : positiveRootSubalgebra h Hℂ) (v : U),
                                u = UniversalEnvelopingAlgebra.ι ℂ (X : gℂ) * v}
                            let negativeRight := Submodule.span ℂ {u : U |
                              ∃ (X : positiveRootSubalgebra h (-Hℂ)) (v : U),
                                u = v * UniversalEnvelopingAlgebra.ι ℂ (X : gℂ)}
                            ∃ pHC : Subalgebra.center ℂ U →ₐ[ℂ] Uh,
                              (∀ z : Subalgebra.center ℂ U,
                                (z : U) - ih (pHC z) ∈ positiveLeft ⊔ negativeRight) ∧
                              ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
                                [IsScalarTower ℝ ℂ W] (hW : Module.Finite ℂ W)
                                (δ : Representation ℂ Mhat W),
                                let := hW
                                IsPseudosphericalMType hR δ → (preimageCover C M).IsGenuine δ →
                                ∃! μ : Representation ℂ Khat W,
                                  ∃ hμ : IsSmoothFiniteRepresentation (I := IK) hW μ,
                                    μ.comp (coveredCartanInclusion hR) = δ ∧
                                    Representation.IsIrreducible μ ∧ (preimageCover C K).IsGenuine μ ∧
                                    HasRepresentationLevelAtMost hW μ hμ (compactRootVectors hR) (1 / 2) ∧
                                    ∀ ν : Model A →ₗ[ℝ] ℂ,
                                      let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat)
                                        Qhat Khat m logA δ positiveRoots ν
                                      let : AddCommGroup P.toSubmodule :=
                                        Submodule.addCommGroup (R := ℂ) P.toSubmodule
                                      let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat)
                                        Qhat Khat m logA δ positiveRoots ν
                                      let R := jointActionAlgebra P.toRepresentation d
                                      let κ := jointActionCompactHom P.toRepresentation d
                                      let ρ := (1 / 2 : ℝ) •
                                        (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ positiveRoots, α)
                                      ∃ λ : h →ₗ⁅ℂ⁆ ℂ,
                                        (∀ (X : ahat) (Z : h),
                                          (Z : gℂ) = 1 ⊗ₜ[ℝ]
                                            (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) →
                                          λ Z = (ν + ρ) (eA X)) ∧
                                        let χν := (UniversalEnvelopingAlgebra.lift ℂ λ).comp pHC
                                        HasInfinitesimalCharacter d χν ∧
                                        IsFinitelyGeneratedLieAction d ∧
                                          IsHarishChandraModule (IG := 𝓘(ℝ, Ehat)) (IK := IK)
                                            Khat.subtype P.toRepresentation d ∧
                                          IsFiniteLength R P.toSubmodule ∧
                                          (preimageCover C K).IsGenuine P.toRepresentation ∧
                                          Module.finrank ℂ
                                            (Representation.IntertwiningMap μ P.toRepresentation) = 1 ∧
                                          HasDistinguishedJointTypeSubquotient μ P.toRepresentation d ∧
                                          (∀ s : CompositionSeries (Submodule R P.toSubmodule),
                                            s.head = ⊥ → s.last = ⊤ →
                                            let F := fun i : Fin s.length ↦
                                              (s i.succ) ⧸ ((s i.castSucc).comap (s i.succ).subtype)
                                            ∃! i : Fin s.length,
                                              Module.finrank ℂ (μ.IntertwiningMap
                                                (algebraActionRepresentation κ (F i))) = 1 ∧
                                              ∀ j ≠ i, Module.finrank ℂ (μ.IntertwiningMap
                                                (algebraActionRepresentation κ (F j))) = 0) ∧
                                          ∀ (S₀ : Submodule R P.toSubmodule) (N : Submodule R S₀),
                                            IsSimpleModule R (S₀ ⧸ N) →
                                            (∃ f : μ.IntertwiningMap
                                              (algebraActionRepresentation κ (S₀ ⧸ N)), f ≠ 0) →
                                            let Q₀ := S₀ ⧸ N
                                            let : Module ℝ Q₀ := Module.restrictScalars ℝ ℂ Q₀
                                            let : IsScalarTower ℝ ℂ Q₀ :=
                                              IsScalarTower.restrictScalars ℝ ℂ Q₀
                                            IsHarishChandraModule (IG := 𝓘(ℝ, Ehat)) (IK := IK)
                                              Khat.subtype (algebraActionRepresentation κ Q₀)
                                              (jointActionModuleLieHom P.toRepresentation d Q₀) ∧
                                            (preimageCover C K).IsGenuine
                                              (algebraActionRepresentation κ Q₀) ∧
                                            HasInfinitesimalCharacter
                                              (jointActionModuleLieHom P.toRepresentation d Q₀) χν ∧
                                            ∀ (V : Type*) [AddCommGroup V] [Module ℂ V]
                                              [Module ℝ V] [IsScalarTower ℝ ℂ V]
                                              (π : Representation ℂ Khat V)
                                              (dπ : gℂ →ₗ⁅ℂ⁆ Module.End ℂ V),
                                              IsHarishChandraModule (IG := 𝓘(ℝ, Ehat)) (IK := IK)
                                                Khat.subtype π dπ →
                                              IsSimpleModule (jointActionAlgebra π dπ) V →
                                              (preimageCover C K).IsGenuine π →
                                              HasInfinitesimalCharacter dπ χν →
                                              (∃ f : μ.IntertwiningMap π, f ≠ 0) →
                                              ∃ e : V ≃ₗ[ℂ] Q₀,
                                                (∀ (k : Khat) (v : V), e (π k v) =
                                                  algebraActionRepresentation κ Q₀ k (e v)) ∧
                                                ∀ (X : gℂ) (v : V), e (dπ X v) =
                                                  jointActionModuleLieHom
                                                    P.toRepresentation d Q₀ X (e v) := by
  classical
  let Q := subgroupSchemePoints G B pt
  let K := cartanFixedSubgroup θ
  let M := compactCartanIntersection θ Q
  let : IsTopologicalGroup Ghat := topologicalGroup_of_lieGroup 𝓘(ℝ, Ehat) ∞
  let : GeometricallyConnected (G.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcompact, a, ha, hs, hsi,
      φ, rot, hR, hActualExtension, hRestriction⟩ :=
    exists_original_pseudospherical_compact_extension
      G ϑ hϑ θ hreal hc C hC.1 hG B hB
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcompact
  let := ha
  have h_actual_extension
      (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
      [IsScalarTower ℝ ℂ W] (hW : Module.Finite ℂ W)
      (δ : Representation ℂ (C.preimage M) W) (hps : IsPseudosphericalMType hR δ)
      (hgen : (preimageCover C M).IsGenuine δ) :
      ∃! μ : Representation ℂ (C.preimage K) W,
        ∃ hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Fin nK → ℝ)) hW μ,
          μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
          (preimageCover C K).IsGenuine μ ∧
          HasRepresentationLevelAtMost hW μ hμ (compactRootVectors hR) (1 / 2) := by
    obtain ⟨μ, ⟨hμ, hres, hirr, hlevel⟩, huniq⟩ := hActualExtension W hW δ hps
    have hMK : M ≤ K := (compactCartanIntersection_eq θ Q).le.trans inf_le_right
    have hgμ : (preimageCover C K).IsGenuine μ :=
      isGenuine_compactExtension_of_restriction C M K hMK δ μ hres hgen
    refine ⟨μ, ⟨hμ, hres, hirr, hgμ, hlevel⟩, ?_⟩
    rintro μ' ⟨hμ', hres', hirr', _, hlevel'⟩
    exact huniq μ' ⟨hμ', hres', hirr', hlevel'⟩
  have h_finiteness
      {nB : ℕ} [ChartedSpace (Fin nB → ℝ) (C.preimage Q)]
      [LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ (C.preimage Q)] [Finite (C.preimage M)]
      {A₀ W : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
      [FiniteDimensional ℝ A₀] [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
      (m : C.preimage Q →* C.preimage M) (logA : C.preimage Q →* Multiplicative A₀)
      (δ : Representation ℂ (C.preimage M) W) (roots : Finset (A₀ →ₗ[ℝ] ℝ))
      (ν : A₀ →ₗ[ℝ] ℂ) (hm : Continuous m)
      (hlog : ContMDiff 𝓘(ℝ, Fin nB → ℝ) 𝓘(ℝ, A₀) ∞
        (fun x : C.preimage Q ↦ (logA x).toAdd))
      (hBK : ∀ x : Ghat, ∃ (b : C.preimage Q) (k : C.preimage K),
        (b : Ghat) * (k : Ghat) = x) :
      let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat)
        (C.preimage Q) (C.preimage K) m logA δ roots ν
      let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
      let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat)
        (C.preimage Q) (C.preimage K) m logA δ roots ν
      IsFinitelyGeneratedLieAction d ∧
        IsHarishChandraModule (IG := 𝓘(ℝ, Ehat)) (IK := 𝓘(ℝ, Fin nK → ℝ))
          (C.preimage K).subtype P.toRepresentation d ∧
        IsFiniteLength (jointActionAlgebra P.toRepresentation d) P.toSubmodule := by
    intro P d
    have hfg := isFinitelyGeneratedLieAction_original_normalizedPrincipalSeries
      G hG ϑ hϑ θ hreal hc C hC B hB m logA δ roots ν hm hlog
    have hi : ContMDiff 𝓘(ℝ, Fin nK → ℝ) 𝓘(ℝ, Ehat) ∞
        ((C.preimage K).subtype : C.preimage K → Ghat) :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom
        (C.preimage K).subtype continuous_subtype_val
    have hhc : IsHarishChandraModule (IG := 𝓘(ℝ, Ehat)) (IK := 𝓘(ℝ, Fin nK → ℝ))
        (C.preimage K).subtype P.toRepresentation d :=
      (isHarishChandraModule_normalizedPrincipalSeries_iff 𝓘(ℝ, Ehat)
        (C.preimage Q) (C.preimage K) 𝓘(ℝ, Fin nK → ℝ)
        m logA δ roots ν hi hBK).mpr hfg
    exact ⟨hfg, hhc, isFiniteLength_original_harishChandraModule
      G hG ϑ hϑ θ hreal hc C hC hcompact P.toSubmodule P.toRepresentation d hhc⟩
  -- The unique genuine compact extension is derived above from Proposition 5.2.
  -- Its compatible split torus for the prescribed Borel is supplied by the proved
  -- theorem exists_original_compatible_splitMaximalTorus.
  -- DRAFT milestone DC-original-roots: identify the actual torus differential
  -- with the original Cartan and choose the positive roots from the actual Borel
  -- differential image. The half-sum is this original positive set, not arbitrary.
  -- DRAFT milestone DC-original-normalization: retain the original algebraic Borel
  -- section/projection and the split-factor identity from the geometric construction.
  -- DRAFT milestone DC-atlas: move the constructed compact factor to the actual
  -- extension atlas by smoothness of the continuous identity monoid homomorphism.
  -- The local h_finiteness route uses the two distinct named original finiteness
  -- obligations, not hypotheses in this principal theorem. Their proofs remain
  -- unfinished in OriginalPrincipalSeriesFiniteness; no finiteness is certified here.
  -- DRAFT milestone DC-composition: apply compact multiplicity exactness along
  -- every composition series after the original finite-length theorem is available.
  -- DRAFT milestone DC-genuine: derive negative action of the same original covering
  -- involution on μ, induction and each quotient, using original left equivariance.
  -- DRAFT milestone DC-original-character: construct the complexified actual
  -- covering Cartan, its coordinates and its original regular positive element;
  -- obtain opposite PBW projection from HarishChandraProjection, extend ν+ρ
  -- on actual real Cartan generators, and prove the actual induced-function
  -- center action by identity evaluation and centrality, then descend to J.
  -- DRAFT milestone DC-fixed-character: use the original Harish-Chandra
  -- subquotient theorem and Lemma 4.11 to compare every irreducible genuine
  -- HC representative with χν containing μ to this actual μ-containing quotient.
  -- This is not the already available preservation-of-HC subquotient theorem.
  -- The original stable torus, Borel intersection and inducing normalization are
  -- conclusions, not added original hypotheses. This draft has no verified witness.
  sorry

/-
At fixed infinitesimal character, Proposition 5.6(3) concerns the
distinguished irreducible constituents J of Definition 5.5. For the
connected double cover of SL₂(ℝ), the full inductions from the genuine
type of compact weight 1/2 at parameters ±1/2 have the same Casimir
scalar, but the raising operator vanishes at weight -3/2 for only one
of the two parameters. The Weyl-parameter comparison therefore requires
the intertwining operator on the constituent containing μ.

Part (4) composes the inducing-type parametrization with the corrected
restriction bijection
`exists_original_pseudospherical_global_central_character_bijection`.
The exclusions are Sp(4n, ℝ) for n ≥ 1 and Spin(r + 1, r) for r ≥ 2.

The comparison with the Langlands subquotient also requires
standardization at singular parameters.
-/

end Langlands.RealCoveringGroups
