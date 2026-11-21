import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitTorusComponentNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanComponents

/-! # Geometry of the original compact components -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule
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

local instance originalSphericalComponentTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance originalSphericalComponentFinite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 210000 in
/-- The original split torus and prescribed rotations supply the
geometric conditions needed for spherical petite component passage.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem original_spherical_component_geometry
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ)
    (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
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
    ∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      ∀ (eA : Lie[T] ≃ₗ[ℝ] a),
        (∀ X, (eA X : Lie[G]) =
          LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) t X) →
        (∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G])) →
        (∀ X Y : a, ⁅(X : Lie[G]), (Y : Lie[G])⁆ = 0) →
        ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]),
          (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := 𝓘(ℝ, V)) a K.subtype θ hs hi α (φ α)) →
          ∀ (rot : a.root → ℝ → K),
            (∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := 𝓘(ℝ, V)) K.subtype (φ α) (rot α)) →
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
                let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
                (LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) t).toLinearMap.range =
                  a.toSubmodule ∧
                Finite ↥(A ⊓ K) ∧
                Subgroup.normalizer (A.comap C.subtype : Set C) =
                  (Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))).comap C.subtype ∧
                (∀ x : Sℝ ⟶ G.X, ∃ m : ↥(A ⊓ K), (m : Sℝ ⟶ G.X) ∈ connectedComponent x) ∧
                (∀ k : K, (k : Sℝ ⟶ G.X) ∈ connectedComponent (1 : Sℝ ⟶ G.X) ↔
                  k ∈ connectedComponent (1 : K)) ∧
                ∀ (m : ↥(A ⊓ K)) (α : a.root),
                  let g : K := ⟨m.val, m.property.2⟩
                  (∀ s, g * rot α s * g⁻¹ = rot α s) ∨
                    (∀ s, g * rot α s * g⁻¹ = rot α (-s)) := by
  classical
  intro T _ _ _ t K A a _ _ eA heA ha hab φ hφ rot hr f hf hdf χ _ hχ hχall hdχ C
  have ht : (LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) t).toLinearMap.range =
      a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨v, rfl⟩
      exact (heA v) ▸ (eA v).property
    · intro hX
      obtain ⟨v, hv⟩ := eA.surjective ⟨X, hX⟩
      exact ⟨v, (heA v).symm.trans (congrArg Subtype.val hv)⟩
  let : C.Normal := connectedComponentOfOne_normal _
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
  let : Smooth (G.X.left ↘ Spec R) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec R) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  obtain ⟨dθ, hDθ, hInv, hPos, hRad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hθ hc
  let := hRad
  obtain ⟨hm, _, _, _, _, hk⟩ :=
    exists_original_compactCartan_mem_connectedComponent G P θ hP hT ϑ hϑ hθ hc hs hi
      a eA heA ha hab φ rot hφ hr f hf hdf χ hχ hχall hdχ
  have hmeet (x : Sℝ ⟶ G.X) : ∃ m : ↥(A ⊓ K), (m : Sℝ ⟶ G.X) ∈ connectedComponent x := by
    obtain ⟨m, hm⟩ := hm x
    exact ⟨⟨m.val, m.property.2, m.property.1⟩, hm⟩
  have hcomponent (k : K) : (k : Sℝ ⟶ G.X) ∈ connectedComponent (1 : Sℝ ⟶ G.X) ↔
      k ∈ connectedComponent (1 : K) := by
    change (k : Sℝ ⟶ G.X) ∈ C ↔ k ∈ Subgroup.connectedComponentOfOne K
    rw [← hk]
    exact (QuotientGroup.eq_one_iff (k : Sℝ ⟶ G.X)).symm
  have hn : Subgroup.normalizer (A.comap C.subtype : Set C) =
      (Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))).comap C.subtype := by
    apply normalizer_comap_subtype_eq_of_component_centralizer
    · have h := connectedComponentIn_mono (1 : Sℝ ⟶ G.X)
        (Set.subset_univ (A : Set (Sℝ ⟶ G.X)))
      rw [connectedComponentIn_univ] at h
      exact h
    · exact centralizer_componentIn_original_splitTorus (G := G) P hP.1 hT a ht
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ (E G)
  let : Finite ↥(A ⊓ K) := (compact_inter_original_splitTorus_finite_and_sq_eq_one G P hP.1 hT K).1
  let : IsMonHom (P.arrow.hom.hom.left.asOver (Spec R)) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
  have hts : ContMDiff (Iₐ T) (Iₐ G) ∞ t :=
    contMDiff_realPointsMap T.X.left P.arrow.hom.hom.left
  have hconj (m : ↥(A ⊓ K)) (α : a.root) :
      let g : K := ⟨m.val, m.property.2⟩
      (∀ s, g * rot α s * g⁻¹ = rot α s) ∨
        (∀ s, g * rot α s * g⁻¹ = rot α (-s)) :=
    normalizedRootRotation_conj_eq_or_reverse_of_torus_image θ hs hi t hts
      (Langlands.Tori.realPoints_mul_comm T hT) a ht ha α (φ α) (hφ α) (rot α) (hr α)
      ⟨m.val, m.property.2⟩ m.property.1
  exact ⟨ht, inferInstance, hn, hmeet, hcomponent, hconj⟩

end Langlands.RealCoveringGroups
