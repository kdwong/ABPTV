import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalSphericalGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSphericalComponentGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIdentitySphericalPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylBaseIndependence

/-! # The full original spherical petite assertions in type D -/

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

local instance typeDFullSphericalTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance typeDFullSphericalFinite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8500000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- Both spherical assertions hold on the full original split type D
compact group in rank at least four. The Weyl identification uses the
prescribed quarter rotations as the root reflection representatives.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_typeDOriginalFull_sphericalPetite_iff_and_individual
    [IsKilling ℝ Lie[G]] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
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
    {n : ℕ} (hn : 4 ≤ n + 2) (e₀ : LieAlgebra.Orthogonal.typeD (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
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
                let N := K ⊓ Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))
                let Q := IsKilling.rootSystem a
                let Z := fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (rot α) (hr α).2.1
                ∃ (w : N ⧸ A.subgroupOf N ≃* Q.weylGroup) (v : a.root → N),
                  (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
                  (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q α) ∧
                  ∀ b : Q.Base, SphericalPetiteClassification Q b A K Z w := by
  classical
  intro T _ _ _ t K A a _ _ eA heA ha hab φ hφ rot hr f hf hdf χ _ hχ hχall hdχ N Q Z
  let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
  obtain ⟨ht, hfinite, hn, hmeet, hcomponent, hconj⟩ :=
    original_spherical_component_geometry G ϑ hϑ θ hθ hc hs hi P hP hT
      a eA heA ha hab φ hφ rot hr f hf hdf χ hχ hχall hdχ
  let := hfinite
  obtain ⟨j, s, hj, hL, hcL, curves, hzero, b, w, hcurves, ⟨r, hrep, hw⟩, hclass⟩ :=
    exists_typeDOriginalIdentity_sphericalPetite_with_quarter_turns G ϑ hϑ θ hθ hc hs hi hK
      P hP.1 hT hn e₀ a ht ha hab hcomponent φ hφ rot hr
  let := s
  let := hL
  let := hcL
  obtain ⟨q, hq, hfull⟩ := exists_sphericalPetite_full_of_compact_identity_image Q b A K C
    j hj hn hmeet hcomponent rot (fun α ↦ (hr α).1) (fun α ↦ (hr α).2.1)
    hconj curves hzero hcurves w hclass
  let v (α : a.root) : N :=
    ⟨(r α).val.val, (hrep α).symm ▸ (rot α (Real.pi / 2)).property,
      show (r α).val ∈ (Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))).comap C.subtype
        from hn ▸ (r α).property.2⟩
  refine ⟨q.symm.trans w, v, hrep, ?_, ?_⟩
  · intro α
    rw [MulEquiv.trans_apply, ← hq (r α) (v α) rfl, q.symm_apply_apply]
    exact hw α
  · intro b'
    obtain ⟨hclasses, hindividual⟩ := hfull
    constructor
    · intro σ hσ
      exact (hclasses σ hσ).trans (isPetiteWeylRepresentation_base_iff Q b b' _)
    · intro τ hs hi hp
      obtain ⟨hi', hp'⟩ := hindividual τ hs hi hp
      exact ⟨hi', (isPetiteWeylRepresentation_base_iff Q b b' _).mp hp'⟩

end Langlands.RealCoveringGroups
