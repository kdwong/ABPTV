import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCRotationDeterminantFromCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EndpointPeriods
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDiagonalRecovery
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalTypeCMetaplecticPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanLieComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCBasedWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCHalfDeterminantLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedWeylReflection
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

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Matrix RealCoveringGroup RootPairing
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

local instance typeCRecoveryTangentFinite : FiniteDimensional ℝ Tangent :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

local instance typeCRecoveryAlgebraicGroup : IsAlgebraicGroup G.X.left (Spec R) := {
  toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
  toLocallyOfFiniteType := inferInstance }

local instance typeCRecoveryRegularity {V H U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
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

This strengthened comparison retains the based Weyl isomorphism.
-/
theorem exists_original_typeC_metaplecticPetiteTable_and_basedWeyl_recovered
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
                    (∀ X : a, mulAutDifferential θ hs hi (X : Tangent) = -(X : Tangent)) ∧
                    (∀ α, rot α (4 * Real.pi) = 1) ∧
                    Finite (C.preimage M₀) ∧
                    (∀ ε,
                      let τ := scalarCharacterTwist (χ ε)
                        (Representation.trivial ℂ (D.preimage K) ℂ)
                      ∃ hτ : IsSmoothFiniteRepresentation (I := IC) inferInstance τ,
                        HasRepresentationLevelAtMost _ τ hτ
                          (fun α ↦ rootCompactGenerator (fun t ↦ ek (rot α t))
                            (by rw [(hR.2.2.2.2.2 α).2.1.2.1, map_one])) (1 / 2)) ∧
                    (∃ j : C.preimage M₀ →* D.preimage K,
                      (∀ u : C.preimage M₀, (j u : E) = u.val) ∧
                      Function.Injective (fun ε ↦ (χ ε).comp j) ∧
                      ∀ σ : FDRep ℂ (C.preimage M₀),
                        (preimageCover C M₀).IsGenuine σ.ρ ∧ IsPseudosphericalMType hR σ.ρ ↔
                          Representation.IsIrreducible σ.ρ ∧
                            ∃ ε, ∀ u v, σ.ρ u v = (χ ε (j u) : ℂ) • v) ∧
                    IsTypeCMetaplecticPetiteTable D
                      (fun α ↦ rootCompactGenerator (fun t ↦ ek (rot α t))
                        (by rw [(hR.2.2.2.2.2 α).2.1.2.1, map_one])) eℂ χ ∧
                    ∃ hSimple : LieAlgebra.IsSimple ℝ Tangent,
                      letI := hSimple
                      letI : IsKilling ℝ Tangent := inferInstance
                      letI : IsTriangularizable ℝ a Tangent := hR.2.2.2.2.1
                      let Q := IsKilling.rootSystem a
                      let N := K ⊓ Subgroup.normalizer (A : Set (Matrix.symplecticGroup J ℝ))
                      ∃ (Δ : Q.Base) (s : Δ.support ≃ J) (q : SignedPermutation J ≃* Q.weylGroup)
                        (v : a.root → N),
                        IsEmpty Q.EmbeddedG2 ∧
                        (∀ i j, Δ.cartanMatrix i j = CartanMatrix.C (n + 1) (s i) (s j)) ∧
                        (∀ i : Δ.support, q (typeBStandardSimpleReflection n (s i)) =
                          RootPairing.weylGroup.ofIdx Q i) ∧
                        (∀ α, (v α : Matrix.symplecticGroup J ℝ) = D.proj (ek (rot α (Real.pi / 2)))) ∧
                        (∀ α, q (typeCCompactWeylEquiv (QuotientGroup.mk (v α))) =
                          RootPairing.weylGroup.ofIdx Q α) := by
  classical
  intro hG ϑ hϑ θ hθ hc B₀ hB n eSp J B A₀ K₀ M₀ A K
  obtain ⟨eG, hA, hK, nA, nK, cA, cK, H⟩ :=
    exists_original_typeC_metaplecticPetiteTable G C hp hG ϑ hϑ θ hθ hc B₀ hB n eSp
  let D := symplecticCoverOfEquiv C eG.toMulEquiv
  letI := cA
  letI := cK
  obtain ⟨hLA, hLK, hcomp, a, ha, hs, hi, H⟩ := H
  letI := hLA
  letI := hLK
  letI := hcomp
  letI := ha
  obtain ⟨φ, rot, hR, mK, cD, hLD, ek, eℂ, χ, hek, hsm, hsmi, hχ, hsq, hcartan, hTable⟩ := H
  letI : ChartedSpace (Fin mK → ℝ) ↥(Subgroup.comap D.proj K) := cD
  letI : LieGroup 𝓘(ℝ, Fin mK → ℝ) ∞ ↥(Subgroup.comap D.proj K) := hLD
  letI : ChartedSpace (Fin mK → ℝ) ↥(D.preimage K) := cD
  letI : LieGroup 𝓘(ℝ, Fin mK → ℝ) ∞ ↥(D.preimage K) := hLD
  letI := hR.2.2.2.2.1
  have hkEq : C.preimage K₀ = D.preimage K := Subgroup.ext fun u ↦ hK (C.proj u)
  letI : CompactSpace ↥(Subgroup.comap C.proj K₀) := hcomp
  let hCompD : CompactSpace ↥(D.preimage K) := hkEq ▸ hcomp
  letI : CompactSpace ↥(Subgroup.comap D.proj K) := hCompD
  letI : CompactSpace ↥(D.preimage K) := hCompD
  letI : CompactSpace K₀ := (preimageCover C K₀).surjective.compactSpace
    (preimage_proj_isCoveringMap C K₀ hp).continuous
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  let hSimple := isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hsimple ϑ hϑ θ hθ hc
  letI := hSimple
  let : HasCentralRadical ℝ Tangent :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  obtain ⟨P, hP, hT, hPB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA₀ := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G P B₀ hP hT hB hPB ϑ hϑ θ hθ hc hstable
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let IC := 𝓘(ℝ, Fin mK → ℝ)
  have hCartanLie := hR.2.2.2.1
  have hneg (X : a) : mulAutDifferential θ hs hi (X : Tangent) = -(X : Tangent) := by
    obtain ⟨Y, hY⟩ := (subgroupLieAlgebraEquiv A₀ hCartanLie).surjective X
    have hY' : mfderiv IA (Chart G) A₀.subtype (1 : A₀) Y = (X : Tangent) := by
      rw [← subgroupLieAlgebraEquiv_apply A₀ hCartanLie, hY]
    rw [← hY']
    exact mfderiv_neg_on_borelThetaIntersection G P hP.1 hT ϑ hϑ θ hθ B hA₀ hc
      hCartanLie.1 hs Y
  obtain ⟨d, hExp⟩ := exists_symplecticLieEquiv_of_continuous_group_iso (Chart G) eG
  have hdiag := typeC_diagonalLieCartan_of_groupComparison A₀ a hCartanLie eG hA d hExp
  let p := D.proj.subgroupComap K
  let b := C.proj.comp (C.preimage K₀).subtype
  have hb : ContMDiff IK (Chart G) ∞ b :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ (hp.continuous.comp continuous_subtype_val)
  let compactRotation : a.root → ℝ → D.preimage K := fun α t ↦ ek (rot α t)
  let linearRotation : a.root → ℝ → K := fun α t ↦ p (compactRotation α t)
  have hRα (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have hφ (α : a.root) := (hR.2.2.2.2.2 α).1
  have hη (α : a.root) (t : ℝ) : (linearRotation α t).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : Matrix (J ⊕ J) (J ⊕ J) ℝ)) := by
    have h := typeCPrescribedRootRotation_matrix_exponential b hb eG.toMulEquiv d hExp (φ α)
      (rot α) (hRα α) t
    change ((eG (C.proj (ek (rot α t) : E))) : Matrix (J ⊕ J) (J ⊕ J) ℝ) = _
    rw [hek]
    exact h
  let : Finite M₀ := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA₀).1
  have hsqM := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA₀).2
  have hperiod (α : a.root) : rot α (4 * Real.pi) = 1 := by
    let D₀ := preimageCover C K₀
    have hm : C.proj (rot α Real.pi : E) ∈ M₀ := (hR.2.2.2.2.2 α).2.2
    have hsqK : D₀.proj (rot α Real.pi) ^ 2 = 1 := by
      apply Subtype.ext
      change (C.proj (rot α Real.pi : E)) ^ 2 = 1
      exact congrArg (fun u : M₀ ↦ u.val) (hsqM ⟨C.proj (rot α Real.pi : E), hm⟩)
    exact (AlgebraicDoubleCover.rotation_two_and_four_pi D₀ (rot α) (hRα α).2.2.1 hsqK).2
  obtain ⟨Δ, s, q, v, hG₂, hC, hq, hv, hw⟩ :=
    exists_typeC_based_weyl_of_prescribedQuarter b d a hdiag θ hs hi hneg φ hφ linearRotation hη
  refine ⟨eG, hA, hK, nA, nK, cA, cK, ?_⟩
  refine ⟨hLA, hLK, hcomp, a, ha, hs, hi, φ, rot, hR, ?_⟩
  refine ⟨mK, cD, hLD, ek, eℂ, χ, ?_⟩
  refine ⟨hek, hsm, hsmi, hχ, hsq, hneg, hperiod, finite_preimage_of_finite C M₀,
    ?_, hcartan, hTable, hSimple, Δ, s, q, v, hG₂, hC, hq, (fun α ↦ congrArg Subtype.val (hv α)), hw⟩
  intro ε
  obtain ⟨m, cK', hLK'⟩ := exists_symplecticOrthogonalSubgroup_lieStructure (n + 1)
  letI := cK'
  letI := hLK'
  let IL := 𝓘(ℝ, Fin m → ℝ)
  let : IsTopologicalGroup (D.preimage K) := topologicalGroup_of_lieGroup IC ∞
  have hpK : ContMDiff IC IL ∞ p :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _
      ((eG.continuous.comp (hp.continuous.comp continuous_subtype_val)).subtype_mk _)
  have hγ (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IC ∞ (compactRotation α) := hsm.comp (hRα α).1
  have h₀ (α : a.root) : compactRotation α 0 = 1 := by
    change ek (rot α 0) = 1
    rw [(hRα α).2.1, map_one]
  obtain ⟨w, hw', hdet⟩ := exists_typeC_rotation_determinantWeights_of_coordinates
    b d a (fun H hH ↦ (hdiag H).mp hH) θ hs hi hneg φ hφ linearRotation hη
  have hχs : ContMDiff IC 𝓘(ℝ, ℂ) ∞ (fun u ↦ (χ ε u : ℂ)) :=
    Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom (χ ε) (hχ ε).1)
  let hτ := isSmoothFiniteRepresentation_scalarCharacterTwist (χ ε) hχs
    (inferInstance : Module.Finite ℂ ℂ) (Representation.trivial ℂ (D.preimage K) ℂ)
    (trivialComplexRepresentation_smooth (I := IC))
  exact ⟨hτ, typeC_halfDeterminant_pseudospherical_level D p hpK
     (χ ε) (hχ ε).1 ε (hsq ε) compactRotation hγ h₀ w hw' hdet hτ⟩

end Langlands.RealCoveringGroups

