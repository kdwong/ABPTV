import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSphericalComponentGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIdentitySphericalPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylBaseIndependence

/-! # Spherical petite classification on the full compact subgroup -/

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

local instance originalFullSphericalTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance originalFullSphericalFinite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

variable {Rts X Y : Type*} [Fintype Rts]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (Q : RootPairing Rts ℝ X Y) [Q.IsRootSystem] [Q.IsCrystallographic] [Q.IsReduced]

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6800000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- The original compact component passage preserves both spherical
assertions and the class of each prescribed quarter turn. A comparison
on the compact identity component for one base suffices for every base.

Blueprint: unitary_shimura.common_cover_cartan_compact_identity
-/
theorem exists_originalFull_sphericalPetite_of_identity
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ)
    (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R)))) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let t : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    let A := subgroupSchemePoints G P Sℝ
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let K₁ := Subgroup.connectedComponentOfOne K
    let B := A.comap C.subtype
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
                ∀ (s : a.root ≃ Rts) (j : K₁ →* C),
                  (∀ k : K₁, (j k).val = k.val.val) →
                  ∀ [ChartedSpace V j.range] [LieGroup 𝓘(ℝ, V) ∞ j.range] [CompactSpace j.range]
                    (curve : a.root → ℝ → j.range) (hγ₀ : ∀ α, curve α 0 = 1),
                    (∀ α t, (curve α t).val.val = (rot α t).val) →
                    let N₀ := j.range ⊓ Subgroup.normalizer (B : Set C)
                    let Z₀ := fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (curve α) (hγ₀ α)
                    ∀ (b : Q.Base) (w₀ : N₀ ⧸ B.subgroupOf N₀ ≃* Q.weylGroup)
                      (r : a.root → N₀),
                      (∀ α, (r α).val.val = (rot α (Real.pi / 2)).val) →
                      (∀ α, w₀ (QuotientGroup.mk (r α)) = RootPairing.weylGroup.ofIdx Q (s α)) →
                      SphericalPetiteClassification Q b B j.range Z₀ w₀ →
                      let N := K ⊓ Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))
                      let Z := fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (rot α) (hr α).2.1
                      ∃ (w : N ⧸ A.subgroupOf N ≃* Q.weylGroup) (v : a.root → N),
                        (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
                        (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q (s α)) ∧
                        ∀ b' : Q.Base, SphericalPetiteClassification Q b' A K Z w := by
  classical
  intro T _ _ _ t K _ A C K₁ B a _ _ eA heA ha hab φ hφ rot hr f hf hdf χ _ hχ hχall hdχ
    s j hj _ _ _ curve hγ₀ hγ N₀ Z₀ b w₀ r hrep hw hclass N Z
  obtain ⟨_, hfinite, hn, hmeet, hcomponent, hconj⟩ :=
    original_spherical_component_geometry G ϑ hϑ θ hθ hc hs hi P hP hT
      a eA heA ha hab φ hφ rot hr f hf hdf χ hχ hχall hdχ
  let := hfinite
  obtain ⟨q, hq, hfull⟩ := exists_sphericalPetite_full_of_compact_identity_image Q b A K C
    j hj hn hmeet hcomponent rot (fun α ↦ (hr α).1) (fun α ↦ (hr α).2.1)
    hconj curve hγ₀ hγ w₀ hclass
  let v (α : a.root) : N :=
    ⟨(r α).val.val, (hrep α).symm ▸ (rot α (Real.pi / 2)).property,
      show (r α).val ∈ (Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))).comap C.subtype
        from hn ▸ (r α).property.2⟩
  refine ⟨q.symm.trans w₀, v, hrep, ?_, ?_⟩
  · intro α
    rw [MulEquiv.trans_apply, ← hq (r α) (v α) rfl, q.symm_apply_apply]
    exact hw α
  · intro b'
    obtain ⟨hclasses, htypes⟩ := hfull
    constructor
    · intro σ hσ
      exact (hclasses σ hσ).trans (isPetiteWeylRepresentation_base_iff Q b b' _)
    · intro τ hsτ hiτ hτ
      obtain ⟨hirr, hpet⟩ := htypes τ hsτ hiτ hτ
      exact ⟨hirr, (isPetiteWeylRepresentation_base_iff Q b b' _).mp hpet⟩

end Langlands.RealCoveringGroups
