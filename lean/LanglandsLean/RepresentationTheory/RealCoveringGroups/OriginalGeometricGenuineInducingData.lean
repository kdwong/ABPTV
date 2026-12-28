import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.VectorGroupHom
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSphericalRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveringSubgroupDifferential

/-!
# Original geometric data for genuine normalized induction

The split Cartan of the Borel factorization equals that of the normalized
root family on the cover. The lifted factorization therefore supplies
one positive-root system and one logarithm for the genuine induction
and its simple-reflection comparison.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator Classical

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
attribute [local instance] originalAlgebraicCoverTopologicalGroup
  cartanMatrixCompleteSpace cartanMatrixUnitsChartedSpace

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)
local notation "SL₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

private theorem cartan_eq_of_common_differential
    {U L : Type*} [AddCommGroup U] [Module ℝ U] [LieRing L] [LieAlgebra ℝ L]
    (a b : LieSubalgebra ℝ L) (e : U ≃ₗ[ℝ] a) (f : U ≃ₗ[ℝ] b)
    (h : ∀ X, (e X : L) = f X) : a = b := by
  ext Y
  constructor
  · intro hY
    obtain ⟨X, hX⟩ := e.surjective ⟨Y, hY⟩
    rw [← show (e X : L) = Y from congrArg Subtype.val hX, h X]
    exact (f X).property
  · intro hY
    obtain ⟨X, hX⟩ := f.surjective ⟨Y, hY⟩
    rw [← show (f X : L) = Y from congrArg Subtype.val hX, ← h X]
    exact (e X).property

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7500000 in
/-- The Borel factorization and the integrated root family on the original
cover can be taken in the same split Cartan coordinates.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem exists_original_geometric_genuine_inducing_data
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [IsKilling ℝ (Tangent G)]
    (T B : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B) (hTB : T ≤ B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ (subgroupSchemePoints G B pt) =
      subgroupSchemePoints G T pt)
    (Ehat Ghat : Type*) [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
    [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [ConnectedSpace Ghat]
    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) Ghat)
    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := Chart G) C) :
    let A := (T : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ Q
    let Qhat := C.preimage Q
    let Khat := C.preimage K
    let Mhat := C.preimage M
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
        (hLK : LieGroup IK ∞ Khat) (hLB : LieGroup IB ∞ Qhat),
        let := hLA
        let := hLK
        let := hLB
        ∃ (hcompact : CompactSpace Khat) (hconn : ConnectedSpace Khat) (hfin : Finite Mhat),
        let := hcompact
        let := hconn
        let := hfin
        CompactSpace K ∧
        ContMDiff IK (Chart G) ∞ (C.proj.comp Khat.subtype) ∧
        ContMDiff IK 𝓘(ℝ, Ehat) ∞ Khat.subtype ∧
        ContMDiff IB 𝓘(ℝ, Ehat) ∞ Qhat.subtype ∧
        (∀ u v : borelThetaIntersection θ Q, Commute (u : pt ⟶ G.X) (v : pt ⟶ G.X)) ∧
        ∃ (a : LieSubalgebra ℝ (Tangent G)) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          IsCartanInvolution (mulAutDifferential θ hs hsi) ∧
          (∀ X : a, mulAutDifferential θ hs hsi (X : Tangent G) = -(X : Tangent G)) ∧
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
            (rot : a.root → ℝ → Khat)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C Q K M θ hs hsi a φ rot)
            (f : a.root → SL₂ →* (pt ⟶ G.X)),
            (∀ α, ContMDiff I₂ (Chart G) ∞ (f α)) ∧
            (∀ α (X : GroupLieAlgebra I₂ SL₂),
              mfderiv I₂ (Chart G) (f α) 1 X = φ α (sl2TangentLieEquiv X)) ∧
            Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤ ∧
            ∃ (nR : ℕ) (R : (pt ⟶ G.X) →* (Matrix (Fin nR) (Fin nR) ℝ)ˣ),
              ContMDiff (Chart G) 𝓘(ℝ, Matrix (Fin nR) (Fin nR) ℝ) ∞ R ∧
              Function.Injective R ∧
              (∀ g, (R (θ g) : Matrix (Fin nR) (Fin nR) ℝ) =
                (↑((R g)⁻¹) : Matrix (Fin nR) (Fin nR) ℝ)ᵀ) ∧
              ∃ (eT : Tangent A ≃ₗ[ℝ] a) (H : a) (c₀ : a ≃ₗ[ℝ] Model A),
                (let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
                 ∀ X, (eT X : Tangent G) =
                   LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j X) ∧
                (∀ X : Tangent G, ⁅(H : Tangent G), X⁆ = 0 ↔ X ∈ a) ∧
                (∀ α : a.root, α.1 H ≠ 0) ∧
                (LieGroups.homLieDifferential (I := IB) (J := Chart G)
                  (C.proj.comp Qhat.subtype)).toLinearMap.range =
                    a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
                      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ∧
                c₀.symm = (LieGroups.lieAlgebraModelEquiv (I := Chart A)
                  (G := pt ⟶ A.X)).toLinearEquiv.symm.trans eT ∧
                ∃ (m : Qhat →* Mhat) (loghat : Qhat →* Multiplicative (Model A)),
                  Continuous m ∧
                  ContMDiff IB 𝓘(ℝ, Model A) ∞ (fun b : Qhat ↦ (loghat b).toAdd) ∧
                  (let dQ := mfderiv IB (Chart G) (C.proj.comp Qhat.subtype) 1
                   ∀ (Y : GroupLieAlgebra IB Qhat) (hY : dQ Y ∈ a),
                     mfderiv IB 𝓘(ℝ, Model A) (fun b : Qhat ↦ (loghat b).toAdd) 1 Y =
                       c₀ ⟨dQ Y, hY⟩) ∧
                  (∀ x : Mhat, m (Subgroup.inclusion (Subgroup.comap_mono
                    ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)) x) = x) ∧
                  loghat.comp (Subgroup.inclusion (Subgroup.comap_mono
                    ((compactCartanIntersection_eq θ Q).le.trans inf_le_left))) = 1 ∧
                  ∃ (b : Ghat → Qhat) (k : Ghat → Khat),
                    ContMDiff 𝓘(ℝ, Ehat) IB ∞ b ∧ ContMDiff 𝓘(ℝ, Ehat) IK ∞ k ∧
                    (∀ g, (b g : Ghat) * (k g : Ghat) = g) := by
  classical
  let A := (T : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let K := cartanFixedSubgroup θ
  let M := compactCartanIntersection θ Q
  let Qhat := C.preimage Q
  let Khat := C.preimage K
  let Mhat := C.preimage M
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) := inferInstanceAs (GeometricallyConnected G.X.hom)
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ (Model G)
  let : CompleteSpace (Model A) := FiniteDimensional.complete ℝ (Model A)
  let : IsTopologicalGroup Ghat := topologicalGroup_of_lieGroup 𝓘(ℝ, Ehat) ∞
  change ∃ nA : ℕ, _
  have hRoot :=
    exists_original_geometric_spherical_root_data G T B hT hSplit hB hTB
      ϑ hϑ θ hreal hc hA
  refine hRoot.elim fun nK₀ z ↦ z.elim fun cK₀ z ↦ z.elim fun hLK₀ z ↦ z.elim fun hcompact₀ z ↦
    z.elim fun nB z ↦ z.elim fun cB z ↦ z.elim fun hLB z ↦ ?_
  refine z.elim fun _ z ↦ z.elim fun _ z ↦ z.elim fun _ z ↦ z.elim fun a z ↦ z.elim fun ha₀ z ↦
    z.elim fun htri z ↦ ?_
  refine z.elim fun eT z ↦ z.elim fun _ z ↦ z.elim fun _ z ↦ z.elim fun _ z ↦ ?_
  refine z.elim fun heT z ↦ ?_
  have z := z.2.2.2.2.2.2.2.2.2
  refine z.elim fun nR z ↦ z.elim fun R z ↦ z.elim fun hRsm z ↦ z.elim fun hRi z ↦ z.elim fun hRθ z ↦ ?_
  refine z.elim fun H z ↦ z.elim fun _ z ↦ z.elim fun _ z ↦ z.elim fun hH z ↦ z.elim fun hreg z ↦
    z.elim fun _ z ↦ z.elim fun _ z ↦ ?_
  refine z.elim fun m z ↦ z.elim fun logA z ↦ z.elim fun c₀ z ↦ z.elim fun _ z ↦ ?_
  refine z.elim fun hmc z ↦ z.elim fun hlogs z ↦ z.elim fun _ z ↦ z.elim fun hret z ↦ z.elim fun _ z ↦
    z.elim fun hsim z ↦ z.elim fun hlocal z ↦ z.elim fun hfinite z ↦ z.elim fun hsquare z ↦ ?_
  have hBi := z.2.2.1
  have hQimage := z.2.2.2.1
  have hc₀ := z.2.2.2.2.2.1
  have hlogCartan := z.2.2.2.2.2.2.2.2.2.1
  have z := z.2.2.2.2.2.2.2.2.2.2
  refine z.elim fun b z ↦ z.elim fun k z ↦ z.elim fun hbs z ↦ z.elim fun hks z ↦ z.elim fun hbk _ ↦ ?_
  let := cK₀
  let := hLK₀
  let := hcompact₀
  let := cB
  let := hLB
  let := ha₀
  let := htri
  let : Finite M := hfinite
  let : SimplyConnectedSpace m.ker := hsim
  let : LocallyPathConnectedSpace m.ker := hlocal
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcompact, hconn, hKproj, aR, haR, hs, hsi, hcartan,
    hneg, φ, rot, f, _, hR, hf, hdf, _, hgen, _, eR, _, heR, _⟩ :=
    exists_normalized_family_on_splitCartan G T hT hSplit ϑ hϑ θ hreal Q hA hc C hC.1
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcompact
  let := haR
  have haeq : aR = a :=
    cartan_eq_of_common_differential aR a eR eT (fun X ↦ (heR X).trans (heT X).symm)
  subst aR
  let cT := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
  have hcoord : c₀.symm = cT.toLinearEquiv.symm.trans eT := by
    apply LinearEquiv.ext
    intro X
    apply Subtype.ext
    change (c₀.symm X : Tangent G) = (eT (cT.symm X) : Tangent G)
    have h := (hc₀ (cT.symm X)).trans (heT (cT.symm X)).symm
    have hx : LieGroups.lieAlgebraModelEquiv (I := Chart A)
        (G := pt ⟶ A.X) (cT.symm X) = X := cT.apply_symm_apply X
    rwa [hx] at h
  let hM : M = Q ⊓ K := compactCartanIntersection_eq θ Q
  have hlogM : logA.comp (Subgroup.inclusion (hM.le.trans inf_le_left)) = 1 :=
    MonoidHom.ext fun x ↦ vectorGroupHom_eq_one_of_sq_eq_one
      (logA.comp (Subgroup.inclusion (hM.le.trans inf_le_left))) (hsquare x)
  obtain ⟨mhat, hmhat, hmret, _, bhat, khat, hbhat, hkhat, hprod, _⟩ :=
    exists_covering_distinguishedPrincipalSeries_of_cartan_factors.{_, _, _, _, _, _, _, 0}
      C hC Q K M hM
      m logA hmc hlogs hret hlogM b k (fun g ↦ (hbk g).1) hbs hks (fun g ↦ (hbk g).2.1)
  let cQhat := coverPreimageChartedSpace (V := Fin nB → ℝ) C Q hC.1
  let hLQhat := coverPreimage_lieGroup (V := Fin nB → ℝ) C Q hC.1
  let := cQhat
  let := hLQhat
  let : Finite C.proj.ker := proj_ker_finite C
  let : Finite Mhat := finite_comap_of_finite_ker C.proj M
  have hKi : ContMDiff 𝓘(ℝ, Fin nK → ℝ) 𝓘(ℝ, Ehat) ∞ Khat.subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom Khat.subtype continuous_subtype_val
  have hkSmooth : ContMDiff 𝓘(ℝ, Ehat) 𝓘(ℝ, Fin nK → ℝ) ∞ khat := by
    let cKhat₀ := coverPreimageChartedSpace (V := Fin nK₀ → ℝ) C K hC.1
    let hLKhat₀ := coverPreimage_lieGroup (V := Fin nK₀ → ℝ) C K hC.1
    let := cKhat₀
    let := hLKhat₀
    have hid : ContMDiff 𝓘(ℝ, Fin nK₀ → ℝ) 𝓘(ℝ, Fin nK → ℝ) ∞
        (id : Khat → Khat) :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom (MonoidHom.id Khat) continuous_id
    exact hid.comp hkhat
  have hAcomm (x y : borelThetaIntersection θ Q) : Commute (x : pt ⟶ G.X) (y : pt ⟶ G.X) := by
    let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
    have hrange : borelThetaIntersection θ Q = j.range := hA
    have hmem (t : borelThetaIntersection θ Q) : (t : pt ⟶ G.X) ∈ j.range := by
      rw [← hrange]
      exact t.property
    obtain ⟨u, hu⟩ := hmem x
    obtain ⟨v, hv⟩ := hmem y
    rw [← hu, ← hv]
    exact (show Commute u v from Langlands.Tori.realPoints_mul_comm _ hSplit u v).map j
  let loghat := logA.comp (C.proj.subgroupComap Q)
  obtain ⟨hQi, hloghat, hQrange, hloghatCartan⟩ :=
    covering_borel_differential_range_and_logarithm C hC Q hBi logA hlogs a c₀ hlogCartan
  have hloghatM : loghat.comp (Subgroup.inclusion (Subgroup.comap_mono
      ((compactCartanIntersection_eq θ Q).le.trans inf_le_left))) = 1 := by
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun hlogM (C.proj.subgroupComap M x)
  exact ⟨nA, nK, nB, cA, cK, cQhat, hLA, hLK, hLQhat, hcompact, hconn, inferInstance,
    hcompact₀, hKproj, hKi, hQi, hAcomm, a, ha₀, hs, hsi, hcartan, hneg, φ, rot, hR, f, hf, hdf, hgen,
    nR, R, hRsm, hRi, hRθ, eT, H, c₀, heT, hH, hreg, hQrange.trans hQimage, hcoord,
    mhat, loghat, hmhat, hloghat, hloghatCartan, hmret, hloghatM,
    bhat, khat, hbhat, hkSmooth, hprod⟩

end Langlands.RealCoveringGroups
