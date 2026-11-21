import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalClassicalPetiteIdentity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFullSphericalPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalPetiteClassification

/-! # Lemma 10.9 for the original classical split linear group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)
local notation "Lie[" G "]" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ Grp.X G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local instance originalClassicalPetiteTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance originalClassicalPetiteFinite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8500000 in
set_option synthInstance.maxHeartbeats 230000 in
/-- The constituent and individual petite assertions for the original
classical split linear group, for each pseudospherical Cartan character.
The Weyl isomorphism is specified by all original quarter turns and
works for every simple base.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_originalClassical_petite_iff_and_individual
    [HasCentralRadical ℝ Lie[G]] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ)
    (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (Iₐ G) ∞ (cartanFixedSubgroup θ).subtype)
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let t : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let A := subgroupSchemePoints G P Sℝ
    let D := derivedSeries ℝ Lie[G] 1
    let : IsKilling ℝ D := isKilling_derivedSeries
    ∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      ∀ (eA : Lie[T] ≃ₗ[ℝ] a),
        (∀ X, (eA X : Lie[G]) =
          LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) t X) →
        (∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G])) →
        (∀ X Y : a, ⁅(X : Lie[G]), (Y : Lie[G])⁆ = 0) →
        HasClassicalDerivedCartanTypes a →
        ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]),
          (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := 𝓘(ℝ, V)) a K.subtype θ hs hi α (φ α)) →
          ∀ (rot : a.root → ℝ → K),
            ∀ (hr : ∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := 𝓘(ℝ, V))
              K.subtype (φ α) (rot α)),
            ∀ (f : a.root → RealCoveringGroup.RealSL 2 →* (Sℝ ⟶ G.X)),
              (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Iₐ G) ∞ (f α)) →
              (∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
                mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Iₐ G) (f α) 1 v = φ α (sl2TangentLieEquiv v)) →
              ∀ (χ : a.root → CharacterGroup R T),
                let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
                (∀ α, χ α ≠ (0 : T ⟶ 𝔾ₘ R) ∧ IsAlgebraicAdjointWeight G.X.left
                  T.X.left P.arrow.hom.hom.left (χ α) (φ α sl2E)) →
                (∀ ξ : CharacterGroup R T, ξ ≠ (0 : T ⟶ 𝔾ₘ R) →
                  (∃ X : Lie[G], X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left
                    T.X.left P.arrow.hom.hom.left ξ X) → ∃ α, χ α = ξ) →
                (∀ α X, characterTangentFunctional T (χ α) X = α.1 (eA X)) →
                ∀ (c : a.root → CocharacterGroup R T),
                  (∀ α, mfderiv 𝓘(ℝ, ℝ) (Iₐ G) (cocharacterRealMap (c α ≫ P.arrow))
                    (1 : ℝˣ) (1 : ℝ) = φ α sl2H) →
                  let N : Subgroup (Sℝ ⟶ G.X) := K ⊓ Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))
                  let : (A.subgroupOf N).Normal := normal_subgroupOf_inf_normalizer A K
                  let aD := a.comap D.incl
                  let : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
                  let : IsTriangularizable ℝ aD D := Langlands.RootData.isTriangularizable_comap_ideal a D
                  let Q := IsKilling.rootSystem aD
                  let Z := fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (rot α) (hr α).2.1
                  let iM := Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
                  ∃ (q : a.root ≃ aD.root) (w : N ⧸ A.subgroupOf N ≃* Q.weylGroup) (v : a.root → N)
                      (m : a.root → ↥(A ⊓ K)),
                    (∀ α (X : aD), (q α).1 X = α.1 ⟨X.val.val, X.property⟩) ∧
                    (∀ α, (Q.coroot (q α)).val.val = φ α sl2H) ∧
                    (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
                    (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q (q α)) ∧
                    (∀ α, (m α).val = cocharacterRealMap (c α ≫ P.arrow) (-1)) ∧
                    ∀ δ : ↥(A ⊓ K) →* ℂˣ, (∀ α, (δ (m α) : ℂ) ≠ -1) →
                      ∃ (κ : K →* ℂˣ) (hκ : κ.comp iM = δ),
                        let δR := scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                        let μ₀ := scalarCharacterTwist κ (1 : Representation ℂ K ℂ)
                        let hδ : μ₀.comp iM = δR := by
                          change scalarCharacterTwist (κ.comp iM) (1 : Representation ℂ ↥(A ⊓ K) ℂ) =
                            scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                          rw [hκ]
                        ∀ b : Q.Base, PetiteWeylClassification (I := 𝓘(ℝ, V)) Q b A K Z w hδ := by
  classical
  intro T _ _ _ t K A D _ a _ _ eA heA ha hab hClassical φ hφ rot hr f hf hdf χ _ hχ hχall hdχ
    c hdc N _ aD _ _ Q Z iM
  have ht : (LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) t).toLinearMap.range =
      a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      exact heA Y ▸ (eA Y).property
    · intro hX
      obtain ⟨Y, hY⟩ := eA.surjective ⟨X, hX⟩
      exact ⟨Y, (heA Y).symm.trans (congrArg Subtype.val hY)⟩
  have identity := exists_originalClassicalIdentity_sphericalPetite G ϑ hϑ θ hθ hc hs hi
    (V := V) hK P hP hT
  have spherical := identity a ht ha hab hClassical φ hφ rot hr
  obtain ⟨q, j, hq, hj, s, hLie, hLc, curve, hγ₀, Δ, w₀, v₀, hγ, hv₀, hw₀, hclass₀⟩ := spherical
  letI := s
  letI := hLie
  letI := hLc
  have full := exists_originalFull_sphericalPetite_of_identity G Q ϑ hϑ θ hθ hc hs hi
    (V := V) P hP hT
  have fullSpherical := full a eA heA ha hab φ hφ rot hr f hf hdf χ hχ hχall hdχ
    q j hj curve hγ₀ hγ Δ w₀ v₀ hv₀ hw₀ hclass₀
  obtain ⟨w, v, hv, hreflect, hclass⟩ := fullSpherical
  have twist := original_pseudospherical_petiteClassification_of_spherical G Q ϑ hϑ θ hθ hc hs hi
    (V := V) hK P hP hT
  have characters := twist a eA heA ha hab φ hφ rot hr f hf hdf χ hχ hχall hdχ c hdc
  obtain ⟨m, hm, htwist⟩ := characters
  refine ⟨q, w, v, m, hq, ?_, hv, hreflect, hm, htwist w hclass⟩
  intro α
  exact (ambientRootHom_H_eq_derived_coroot a (mulAutDifferential θ hs hi) ha
    α (q α) (hq α) (φ α) (hφ α).2.1 (hφ α).2.2.2.1 (hφ α).2.2.2.2.2).symm

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 11000000 in
set_option synthInstance.maxHeartbeats 230000 in
/-- ABPTV Lemma 10.9 for the original classical split linear group.
The same Weyl identification works for every pseudospherical character
and every simple base, including for the individual multiplicities.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_originalClassical_petite_classification
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (B : Subgroup (Sℝ ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P Sℝ) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    let t : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let A := subgroupSchemePoints G P Sℝ
    let N : Subgroup (Sℝ ⟶ G.X) := K ⊓ Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))
    let : (A.subgroupOf N).Normal := normal_subgroupOf_inf_normalizer A K
    let iM := Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
    let : HasCentralRadical ℝ Lie[G] := (exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc).1
    let D := derivedSeries ℝ Lie[G] 1
    let : IsKilling ℝ D := isKilling_derivedSeries
    (∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      (LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) t).toLinearMap.range = a.toSubmodule →
        HasClassicalDerivedCartanTypes a) →
    ∃ (nK : ℕ) (sK : ChartedSpace (Fin nK → ℝ) K),
      letI := sK
      let J := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLie : LieGroup J ∞ K) (hKc : CompactSpace K),
        letI := hLie
        letI := hKc
        ∃ (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
          (a : LieSubalgebra ℝ Lie[G]) (hCarta : a.IsCartanSubalgebra),
          letI := hCarta
          ∃ hSplit : IsTriangularizable ℝ a Lie[G],
            letI := hSplit
            let aD := a.comap D.incl
            letI : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
            letI : IsTriangularizable ℝ aD D := Langlands.RootData.isTriangularizable_comap_ideal a D
            let Q := IsKilling.rootSystem aD
            (LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) t).toLinearMap.range = a.toSubmodule ∧
            ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G])
              (rot : a.root → ℝ → K) (χ : a.root → CharacterGroup R T) (c : a.root → CocharacterGroup R T),
              (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := J) a K.subtype θ hs hi α (φ α)) ∧
              (∀ α, IsAlgebraicCoroot P.arrow (χ α) (c α)) ∧
              (∀ ξ : CharacterGroup R T, ξ ≠ (0 : T ⟶ 𝔾ₘ R) →
                (∃ X : Lie[G], X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left
                  T.X.left P.arrow.hom.hom.left ξ X) → ∃ α, χ α = ξ) ∧
              ∃ hr : ∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := J) K.subtype (φ α) (rot α),
                let Z := fun α ↦ rootCompactGenerator (I := J) (rot α) (hr α).2.1
                ∃ (q : a.root ≃ aD.root) (w : N ⧸ A.subgroupOf N ≃* Q.weylGroup)
                  (v : a.root → N) (m : a.root → ↥(A ⊓ K)),
                  (∀ α (X : aD), (q α).1 X = α.1 ⟨X.val.val, X.property⟩) ∧
                  (∀ α, (Q.coroot (q α)).val.val = φ α sl2H) ∧
                  (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
                  (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q (q α)) ∧
                  (∀ α, (m α).val = cocharacterRealMap (c α ≫ P.arrow) (-1)) ∧
                  ∀ δ : ↥(A ⊓ K) →* ℂˣ, (∀ α, (δ (m α) : ℂ) ≠ -1) →
                    ∃ (κ : K →* ℂˣ) (hκ : κ.comp iM = δ),
                      let δR := scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                      let μ₀ := scalarCharacterTwist κ (1 : Representation ℂ K ℂ)
                      let hδ : μ₀.comp iM = δR := by
                        change scalarCharacterTwist (κ.comp iM) (1 : Representation ℂ ↥(A ⊓ K) ℂ) =
                          scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                        rw [hκ]
                      ∀ b : Q.Base, PetiteWeylClassification (I := J) Q b A K Z w hδ := by
  classical
  intro T _ _ _ _ t K A N _ iM _ D _ hClassical
  have rootData := exists_original_splitLinear_root_data G P θ hP hT ϑ hϑ hθ hc B hA
  obtain ⟨nK, sK, hLie, hKc, hs, hi, hK, a, hCarta, hSplit, eA, hData⟩ := rootData
  obtain ⟨heA, ha, hab, hData⟩ := hData
  obtain ⟨φ, rot, f, χ, c, hφ, hr, hf, hdf, hχ, hχall, hdχ, hcor, hdc⟩ := hData
  letI := sK
  letI := hLie
  letI := hKc
  letI := hCarta
  letI := hSplit
  have ht : (LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) t).toLinearMap.range =
      a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      exact heA Y ▸ (eA Y).property
    · intro hX
      obtain ⟨Y, hY⟩ := eA.surjective ⟨X, hX⟩
      exact ⟨Y, (heA Y).symm.trans (congrArg Subtype.val hY)⟩
  have classification := exists_originalClassical_petite_iff_and_individual G ϑ hϑ θ hθ hc hs hi
    (V := Fin nK → ℝ) hK P hP hT
  have hClassical' := hClassical a ht
  have petite := classification a eA heA ha hab hClassical' φ hφ rot hr f hf hdf χ hχ hχall hdχ c hdc
  obtain ⟨q, w, v, m, hq, hqcor, hv, hw, hm, hpetite⟩ := petite
  exact ⟨nK, sK, hLie, hKc, hs, hi, a, hCarta, hSplit, ht,
    φ, rot, χ, c, hφ, hcor, hχall, hr, q, w, v, m, hq, hqcor, hv, hw, hm, hpetite⟩

end Langlands.RealCoveringGroups
