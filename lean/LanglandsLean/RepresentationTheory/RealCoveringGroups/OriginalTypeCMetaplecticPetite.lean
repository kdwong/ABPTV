import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticAlignedCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticAlignedCompact
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticCompactCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticPrescribedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticTableStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticPrescribedFullTurns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticPseudosphericalCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelCartanIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.OriginalCompatibleTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCActualCompactLieComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealGroup

/-! # The genuine petite table for the original metaplectic group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Matrix RealCoveringGroup
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]

local notation "Tangent" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

local instance originalMetaplecticTangentFinite : FiniteDimensional ℝ Tangent :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

local instance originalMetaplecticAlgebraicGroup : IsAlgebraicGroup G.X.left (Spec R) := {
  toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
  toLocallyOfFiniteType := inferInstance }

local instance originalMetaplecticRegularity {V H U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [Group U] [TopologicalSpace U]
    [ChartedSpace H U] [LieGroup I ∞ U] : LieGroup I (minSmoothness ℝ 3) U :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [ConnectedSpace E]
  (C : AlgebraicDoubleCover (S ⟶ G.X) E)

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
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X))) : ∀
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (n : ℕ) (eSp : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (n + 1)) ℝ),
    let J := Fin (n + 1)
    let B := subgroupSchemePoints G B₀ S
    let A₀ := borelThetaIntersection θ B
    let K₀ := cartanFixedSubgroup θ
    let M₀ := compactCartanIntersection θ B
    let A := symplecticDiagonalMatrixSubgroup J
    let K := symplecticOrthogonalSubgroup J
    ∃ (eG : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup J ℝ),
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
          ∃ (a : LieSubalgebra ℝ Tangent) (ha : a.IsCartanSubalgebra)
            (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
            (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
            let := ha
            ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent)
              (rot : a.root → ℝ → C.preimage K₀)
              (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
                C B K₀ M₀ θ hs hi a φ rot),
              ∃ (mK : ℕ) (c' : ChartedSpace (Fin mK → ℝ) ↥(Subgroup.comap D.proj K)),
                let := c'
                let IC := 𝓘(ℝ, Fin mK → ℝ)
                ∃ (hL' : LieGroup IC ∞ ↥(Subgroup.comap D.proj K)),
                  let := hL'
                  ∃ (ek : ↥(C.preimage K₀) ≃* ↥(Subgroup.comap D.proj K))
                    (eℂ : (ℂ ⊗[ℝ] GroupLieAlgebra IC ↥(Subgroup.comap D.proj K)) ≃ₗ⁅ℂ⁆ Matrix J J ℂ)
                    (χ : Bool → (Subgroup.comap D.proj K →* ℂˣ)),
                    (∀ u : C.preimage K₀, (ek u : E) = u.val) ∧
                    ContMDiff IK IC ∞ ek ∧ ContMDiff IC IK ∞ ek.symm ∧
                    (∀ ε, Continuous (χ ε) ∧ χ ε (preimageCover D K).z = -1) ∧
                    (∀ ε u, (χ ε u : ℂ) ^ 2 =
                      if ε then (symplecticCompactDeterminant J ((D.proj.subgroupComap K) u) : ℂ)
                      else ((symplecticCompactDeterminant J ((D.proj.subgroupComap K) u) : ℂ))⁻¹) ∧
                    (∃ j : C.preimage M₀ →* D.preimage K,
                      (∀ u : C.preimage M₀, (j u : E) = u.val) ∧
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
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  let : ChartedSpace (Model G) E := localHomeomorphPullbackChartedSpace hp.isLocalHomeomorph
  let : LieGroup (Chart G) ∞ E := localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph
  have hC : IsLieGroupDoubleCover (IG := Chart G) (IE := Chart G) C :=
    ⟨hp, (localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph).contMDiff⟩
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  obtain ⟨P, hP, hT, hPB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA₀ := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G P B₀ hP hT hB hPB ϑ hϑ θ hθ hc hstable
  let T := (P : Grp (Over (Spec R)))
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
  let : CompleteSpace BMat := FiniteDimensional.complete ℝ BMat
  let Δ := mulAutDifferential θ hs hi
  have hab (X Y : a) : ⁅(X : Tangent), (Y : Tangent)⁆ = 0 := by
    have h := hneg (⁅X, Y⁆ : a)
    change Δ ⁅(X : Tangent), (Y : Tangent)⁆ = -⁅(X : Tangent), (Y : Tangent)⁆ at h
    rw [Δ.map_lie, hneg X, hneg Y, neg_lie, lie_neg, neg_neg] at h
    have ht : (2 : ℝ) • ⁅(X : Tangent), (Y : Tangent)⁆ = 0 := by
      rw [two_smul]
      exact (congrArg (fun U : Tangent ↦ U + ⁅(X : Tangent), (Y : Tangent)⁆) h).trans
        (neg_add_cancel _)
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  obtain ⟨eG, d, hθd, hd, hde⟩ := exists_typeCOriginal_symplectic_equiv_matching_cartan
    G ϑ hϑ θ hθ hc hs hi eSp a hneg hab
  let jA : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  let dA := LieGroups.homLieDifferential (I := Chart T) (J := Chart G) jA
  have hLie : dA.toLinearMap.range = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨v, rfl⟩
      have hv : (eA v : Tangent) = dA v := heA v
      exact hv ▸ (eA v).property
    · intro hX
      obtain ⟨v, hv⟩ := eA.surjective ⟨X, hX⟩
      exact ⟨v, (heA v).symm.trans (congrArg Subtype.val hv)⟩
  have hA (x : S ⟶ G.X) : x ∈ A₀ ↔ eG x ∈ A := by
    rw [show A₀ = subgroupSchemePoints G P S from hA₀]
    exact symplectic_equiv_image_original_splitCartan G P hP.1 hT eG d hde a hd hLie x
  have hKmap : K₀.map eG.toMonoidHom = K :=
    symplectic_equiv_image_cartanFixed eG d hde θ hs hi hθd
  have hK (x : S ⟶ G.X) : x ∈ K₀ ↔ eG x ∈ K := by
    rw [← hKmap]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ ↦ eG.injective he ▸ hy⟩
  let D := symplecticCoverOfEquiv C eG.toMulEquiv
  have hpD : IsCoveringMap (D.proj : E → Matrix.symplecticGroup J ℝ) :=
    hp.homeomorph_comp eG.toHomeomorph
  have hkEq : C.preimage K₀ = D.preimage K := by
    ext u
    exact hK (C.proj u)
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
    apply isCompact_iff_compactSpace.mp
    rw [← hKmap]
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
  have hek : ContMDiff IK IC ∞ ek :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ek.toMonoidHom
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
    change ek (rot α 0) = 1
    rw [(hr α).2.1, map_one]
  have hadd (α : a.root) (s t : ℝ) :
      liftedRotation α (s + t) = liftedRotation α s * liftedRotation α t := by
    change ek (rot α (s + t)) = ek (rot α s) * ek (rot α t)
    rw [(hr α).2.2.1, map_mul]
  have hπ (α : a.root) : (eG (C.proj (rot α Real.pi : E)) : BMat).IsDiag :=
    (hA _).mp (show C.proj (rot α Real.pi : E) ∈ M₀ from (hR.2.2.2.2.2 α).2.2).1
  have hper (α : a.root) : pK (liftedRotation α (2 * Real.pi)) = 1 := by
    apply Subtype.ext
    have hm : C.proj (rot α Real.pi : E) ∈ M₀ := (hR.2.2.2.2.2 α).2.2
    have hsq₀ := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA₀).2
      ⟨C.proj (rot α Real.pi : E), hm⟩
    have hsq : C.proj (rot α Real.pi : E) ^ 2 = 1 :=
      congrArg (fun u : M₀ ↦ (u : S ⟶ G.X)) hsq₀
    change eG (C.proj (rot α (2 * Real.pi) : E)) = 1
    rw [two_mul, (hr α).2.2.1, Subgroup.coe_mul, map_mul, ← pow_two, hsq, map_one]
  let projectedRotation (α : a.root) := pK ∘ liftedRotation α
  have hη (α : a.root) (t : ℝ) : (projectedRotation α t).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : BMat)) :=
    typeCPrescribedRootRotation_matrix_exponential b hprojK eG.toMulEquiv d hde (φ α) (rot α) (hr α) t
  have hsη (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IC ∞ (projectedRotation α) :=
    hloc.contMDiff.comp (hγ α)
  have h0η (α : a.root) : projectedRotation α 0 = 1 := by simp [projectedRotation, h₀]
  obtain ⟨hphase, hβ, shortRotation, h0ω, hsω, hω, hshort⟩ :=
    exists_typeC_metaplectic_coordinate_curves b d a hd θ hs hi hneg φ hφ projectedRotation hη hsη h0η
  choose l r k hlr hk hroot using fun α ↦
    typeCNormalizedRootGenerator_eq_root_pair b d a (fun H hH ↦ (hd H).mp hH)
      θ hs hi hneg α (φ α) (hφ α)
  have hexp (α : a.root) (t : ℝ) : (projectedRotation α t).val.val = NormedSpace.exp (t •
      (k α • symplecticMatrixRootVector (l α) (r α) -
        (k α)⁻¹ • symplecticMatrixRootVector (r α) (l α))) := by
    rw [hη, hroot]
  have hEntry (x y : J ⊕ J) : ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val x y) :=
    contMDiff_symplecticOrthogonalSubgroup_entry x y
  obtain ⟨e, he⟩ :=
    exists_typeC_actualCompactLieComplexification hEntry hβ shortRotation hsω h0ω hω
  let Q := IsKilling.rootSystem a
  let met (α : a.root) := IsMetaplecticRankOneMap
    (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := Chart G) sl2DoubleCover (F α)
  have hmet : ∃ α : a.root, met α := by
    obtain ⟨α₀, _⟩ := hphase (0 : J)
    by_cases h : Q.IsG2
    · exact ⟨α₀, hG2 h α₀⟩
    · obtain ⟨α, _, hα⟩ := Finset.exists_max_image Finset.univ
        (fun β : a.root ↦ (Q.posRootForm ℤ).rootLength β) ⟨α₀, Finset.mem_univ _⟩
      exact ⟨α, (hlength ((RootPairing.not_isG2_iff_isNotG2 Q).mp h) α).mpr
        (fun β ↦ hα β (Finset.mem_univ _))⟩
  have hne : ∃ α, (rot α Real.pi : E) ^ 2 ≠ 1 := by
    obtain ⟨α, hα⟩ := hmet
    refine ⟨α, fun hh ↦ ?_⟩
    have hz := (prescribedRootElements_sq_eq_kernel_iff_isMetaplectic
      hR hp hprojK f hf hdf F hproj hF α).mpr hα
    exact C.z_ne_one ((congrArg (fun u : C.preimage M₀ ↦ (u : E)) hz).symm.trans hh)
  obtain ⟨L, ⟨hL, hLp⟩, _⟩ := existsUnique_symplecticCoordinateRotationsLift D hpD
  obtain ⟨hshape, hdiff, hfull⟩ := symplectic_prescribed_endpoints_and_fullTurns
    C K₀ hp eG d hde L hL hLp a hd θ hs hi hneg φ hφ rot hr hπ hne
  let j : K →* (S ⟶ G.X) := eG.symm.toMonoidHom.comp K.subtype
  have hj : ContMDiff IC (Chart G) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom j (eG.symm.continuous.comp continuous_subtype_val)
  let : Finite j.ker := by
    rw [j.ker_eq_bot_iff.mpr (eG.symm.injective.comp Subtype.val_injective)]
    infer_instance
  have hjd : Function.Injective (LieGroups.homLieDifferential (I := IC) (J := Chart G) j) :=
    injective_mfderiv_of_finite_ker j hj
  have hjθ (u : K) : θ (j u) = j u := by
    apply (mem_cartanFixedSubgroup θ (j u)).mp
    apply (hK _).mpr
    change eG (eG.symm u.val) ∈ K
    rw [eG.apply_symm_apply]
    exact u.property
  have hjfix (X : GroupLieAlgebra IC K) :
      Δ (LieGroups.homLieDifferential (I := IC) (J := Chart G) j X) =
        LieGroups.homLieDifferential (I := IC) (J := Chart G) j X := by
    have h : θ.toMonoidHom.comp j = j := MonoidHom.ext hjθ
    have hd' := LieGroups.homLieDifferential_comp j θ.toMonoidHom hj hs
    rw [h] at hd'
    exact (DFunLike.congr_fun hd' X).symm
  obtain ⟨_, _, s, ρ, hρ, hρi, hρθ⟩ := exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc
  let : CompleteSpace (Matrix (Fin s) (Fin s) ℝ) := FiniteDimensional.complete ℝ _
  let : Finite ρ.ker := by rw [ρ.ker_eq_bot_iff.mpr hρi]; infer_instance
  have hρd := injective_mfderiv_of_finite_ker ρ hρ
  have hΔ : IsCartanInvolution Δ :=
    isCartanInvolution_of_posDef_derived Δ (mfderiv_one_involutive θ hs hR.2.2.1)
      (posDef_derived_cartanForm_of_faithful_group θ hs hi ρ hρi hρ.continuous hρθ)
  obtain ⟨χ, hχ, hχz, hsq, hχL⟩ := exists_typeC_metaplectic_halfDeterminant_characters
    D hpD j hj hjd Δ hΔ hjfix ρ hρ hρd hβ e he L hL hLp hfull
  let pL : Multiplicative (J → ℝ) →* D.preimage K := L.codRestrict _ (fun t ↦ by
    change (D.proj.comp L) t ∈ K
    rw [hLp]
    exact (typeCCompactPhases t).property)
  let liftedPhase (i : J) (t : ℝ) := pL (Multiplicative.ofAdd (Pi.single i t))
  have hpβ (i : J) : pK ∘ liftedPhase i = typeCCompactCoordinatePhase i := by
    funext t
    apply Subtype.ext
    exact DFunLike.congr_fun hLp _
  have hβ₀ (i : J) : liftedPhase i 0 = 1 := by simp [liftedPhase]
  have hLiftedPhase (i : J) : ContMDiff 𝓘(ℝ, ℝ) IC ∞ (liftedPhase i) := by
    have hsingle : Continuous (fun t : ℝ ↦ (Pi.single i t : J → ℝ)) := by
      apply continuous_pi
      intro j
      by_cases h : j = i
      · subst j
        simp only [Pi.single_eq_same]
        exact continuous_id
      · simpa only [Pi.single_eq_of_ne h] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
    have hct : Continuous (liftedPhase i) := by
      apply continuous_induced_rng.mpr
      change Continuous ((fun x : J → ℝ ↦ L (Multiplicative.ofAdd x)) ∘ fun t ↦ Pi.single i t)
      exact hL.comp hsingle
    intro t
    apply (contMDiffAt_into_pullback (V := Fin mK → ℝ)
      (preimage_proj_isCoveringMap D K hpD).isLocalHomeomorph).mpr
    refine ⟨hct.continuousAt, ?_⟩
    change ContMDiffAt 𝓘(ℝ, ℝ) IC ∞ (pK ∘ liftedPhase i) t
    rw [hpβ i]
    exact (hβ i).contMDiffAt
  let dp := LieGroups.homLieHom (I := IC) (J := IC) pK hloc.contMDiff
  have hbij : Function.Bijective dp :=
    (hloc.mfderivToContinuousLinearEquiv (by simp) (1 : D.preimage K)).bijective
  let dp' := LieEquiv.ofBijective dp hbij
  let ekℂ := (complexificationLieEquiv dp').trans e
  refine ⟨eG, hA, hK, nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hi, φ, rot, hR,
    mK, cD, hLD, ek, ekℂ, χ, fun _ ↦ rfl, hek, heki, fun ε ↦ ⟨hχ ε, hχz ε⟩, hsq, ?_, ?_⟩
  · let Sg := (symplecticCorootSigns : Multiplicative (J → ℤ) →* symplecticGroup J ℝ).range
    have hS (x : Matrix.symplecticGroup J ℝ) : x ∈ Sg ↔ x ∈ A ∧ x ∈ K := by
      rw [mem_range_symplecticCorootSigns_iff]
      exact and_congr_right fun _ ↦ (Matrix.mem_orthogonalGroup_iff (J ⊕ J) ℝ).symm
    have hM : C.preimage M₀ = D.preimage Sg := by
      ext u
      exact (and_congr (hA _) (hK _)).trans (hS _).symm
    let em := MulEquiv.subgroupCongr hM
    let iS : D.preimage Sg →* D.preimage K :=
      Subgroup.inclusion (fun u hu ↦ ((hS (D.proj u)).mp hu).2)
    let jM := iS.comp em.toMonoidHom
    obtain ⟨u, hu, huSq, huGen⟩ := exists_liftedSymplecticSign_halfTurns_generate D L hLp hfull
    let v (α : a.root) := em (prescribedRootElements hR α)
    have hv (α : a.root) : (v α : E) = (rot α Real.pi : E) := rfl
    let χS (ε : Bool) := (χ ε).comp iS
    have hshape' (α : a.root) : (∃ i, v α = u i ∨ v α = (u i)⁻¹) ∨
        ∃ i j, v α = u i * (u j)⁻¹ := by
      rcases hshape α with ⟨i, h | h⟩ | ⟨i, j, h⟩
      · exact Or.inl ⟨i, Or.inl (Subtype.ext (h.trans (hu i).symm))⟩
      · exact Or.inl ⟨i, Or.inr (Subtype.ext (by simpa only [hv, Subgroup.coe_inv, hu] using h))⟩
      · exact Or.inr ⟨i, j, Subtype.ext (by simpa only [hv, Subgroup.coe_mul, Subgroup.coe_inv, hu] using h)⟩
    have hdiff' (i j : J) (hij : i ≠ j) : ∃ α, v α = u i * (u j)⁻¹ := by
      obtain ⟨α, h⟩ := hdiff i j hij
      exact ⟨α, Subtype.ext (by simpa only [hv, Subgroup.coe_mul, Subgroup.coe_inv, hu] using h)⟩
    have hχu (ε : Bool) (i : J) :
        (χS ε (u i) : ℂ) = if ε then -Complex.I else Complex.I := by
      change (χ ε (iS (u i)) : ℂ) = _
      rw [hχL ε (Pi.single i Real.pi) _ (hu i)]
      have hsum : (∑ j : J, ((Pi.single i Real.pi : J → ℝ) j : ℂ)) = (Real.pi : ℂ) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · simp
      rw [hsum]
      cases ε
      · change Complex.exp ((1 : ℂ) * (Real.pi : ℂ) * Complex.I / 2) = Complex.I
        rw [show (1 : ℂ) * (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) / 2 * Complex.I by ring]
        exact Complex.exp_pi_div_two_mul_I
      · change Complex.exp ((-1 : ℂ) * (Real.pi : ℂ) * Complex.I / 2) = -Complex.I
        rw [show (-1 : ℂ) * (Real.pi : ℂ) * Complex.I / 2 = -(Real.pi : ℂ) / 2 * Complex.I by ring]
        exact Complex.exp_neg_pi_div_two_mul_I
    have hchar (δ : C.preimage M₀ →* ℂˣ) (hδ : δ (preimageCover C M₀).z = -1) :
        (∀ α, δ (prescribedRootElements hR α) ≠ -1) ↔ ∃ ε, δ = (χ ε).comp jM := by
      let δS := δ.comp em.symm.toMonoidHom
      have hδS : δS (preimageCover D Sg).z = -1 := hδ
      have h := genuine_pseudospherical_character_iff_of_halfTurns u _ huSq huGen
        v hshape' hdiff' χS hχu δS hδS
      constructor
      · intro hδv
        have hδv' (α : a.root) : δS (v α) ≠ -1 := by
          change δ (em.symm (em (prescribedRootElements hR α))) ≠ -1
          rw [em.symm_apply_apply]
          exact hδv α
        obtain ⟨ε, hε⟩ := h.mp hδv'
        refine ⟨ε, MonoidHom.ext fun x ↦ ?_⟩
        have hx := DFunLike.congr_fun hε (em x)
        change δ (em.symm (em x)) = χ ε (iS (em x)) at hx
        rw [em.symm_apply_apply] at hx
        exact hx
      · rintro ⟨ε, hε⟩ α
        have hδeq : δS = χS ε := MonoidHom.ext fun x ↦ by
          change δ (em.symm x) = χ ε (iS x)
          rw [hε]
          change χ ε (iS (em (em.symm x))) = χ ε (iS x)
          rw [em.apply_symm_apply]
        have hz := h.mpr ⟨ε, hδeq⟩ α
        change δ (em.symm (em (prescribedRootElements hR α))) ≠ -1 at hz
        rwa [em.symm_apply_apply] at hz
    have hsign : Function.Injective (fun ε ↦ (χ ε).comp jM) := by
      intro ε ε' hh
      have heq := congrArg (fun f : C.preimage M₀ →* ℂˣ ↦
        (f (em.symm (u (0 : J))) : ℂ)) hh
      change (χS ε (em (em.symm (u (0 : J)))) : ℂ) =
        (χS ε' (em (em.symm (u (0 : J)))) : ℂ) at heq
      rw [em.apply_symm_apply, hχu, hχu] at heq
      cases ε <;> cases ε' <;> try rfl
      all_goals exfalso
      all_goals have hh' := congrArg Complex.im heq; norm_num at hh'
    have hcomm (x y : C.preimage M₀) : Commute x y := by
      have h := commute_preimage_symplecticCorootSigns D hpD (em x) (em y)
      change x * y = y * x
      exact em.injective (by simpa only [map_mul] using h.eq)
    refine ⟨jM, fun _ ↦ rfl, hsign, ?_⟩
    intro σ
    exact genuine_pseudospherical_scalar_action_iff (preimageCover C M₀)
      (prescribedRootElements hR) hcomm (fun ε ↦ (χ ε).comp jM) hχz hchar σ.ρ
  · exact typeCMetaplecticPetiteTable_of_coordinates D hloc dp' (fun _ ↦ rfl) χ hχ hχz hsq
      liftedRotation hγ h₀ hadd hper l r hlr k hk hexp hphase hβ liftedPhase hLiftedPhase hβ₀ hpβ e he hEntry
      shortRotation hsω h0ω hω hshort

end Langlands.RealCoveringGroups

