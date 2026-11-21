import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalFullSphericalPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalPetiteClassification

/-! # The full original pseudospherical petite assertions in type D -/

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

local instance typeDFullPseudosphericalTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance typeDFullPseudosphericalFinite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 230000 in
/-- The constituent and individual petite assertions for the original
type D split linear group of rank at least four, for each pseudospherical
Cartan character. The Weyl isomorphism is specified by all the original
quarter turns and works for every simple base.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_typeDOriginalFull_petite_iff_and_individual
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
                ∀ (c : a.root → CocharacterGroup R T),
                  (∀ α, mfderiv 𝓘(ℝ, ℝ) (Iₐ G) (cocharacterRealMap (c α ≫ P.arrow))
                    (1 : ℝˣ) (1 : ℝ) = φ α sl2H) →
                  let N := K ⊓ Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))
                  let Q := IsKilling.rootSystem a
                  let Z := fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (rot α) (hr α).2.1
                  let iM := Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
                  ∃ (w : N ⧸ A.subgroupOf N ≃* Q.weylGroup) (v : a.root → N)
                      (m : a.root → ↥(A ⊓ K)),
                    (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
                    (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q α) ∧
                    (∀ α, (m α).val = cocharacterRealMap (c α ≫ P.arrow) (-1)) ∧
                    ∀ δ : ↥(A ⊓ K) →* ℂˣ, (∀ α, (δ (m α) : ℂ) ≠ -1) →
                      ∃ (κ : K →* ℂˣ) (hκ : κ.comp iM = δ),
                        let δR := scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                        let μ₀ := scalarCharacterTwist κ (1 : Representation ℂ K ℂ)
                        let hδ : μ₀.comp iM = δR := by
                          change scalarCharacterTwist (κ.comp iM) (1 : Representation ℂ ↥(A ⊓ K) ℂ) =
                            scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                          rw [hκ]
                        ∀ b : Q.Base, PetiteWeylClassification Q b A K Z w hδ := by
  intro T _ _ _ t K A a _ _ eA heA ha hab φ hφ rot hr f hf hdf χ _ hχ hχall hdχ c hdc N Q Z iM
  obtain ⟨w, v, hv, hreflect, hclass⟩ :=
    exists_typeDOriginalFull_sphericalPetite_iff_and_individual G ϑ hϑ θ hθ hc hs hi hK
      P hP hT hn e₀ a eA heA ha hab φ hφ rot hr f hf hdf χ hχ hχall hdχ
  obtain ⟨m, hm, htwist⟩ :=
    original_pseudospherical_petiteClassification_of_spherical G Q ϑ hϑ θ hθ hc hs hi hK
      P hP hT a eA heA ha hab φ hφ rot hr f hf hdf χ hχ hχall hdχ c hdc
  exact ⟨w, v, m, hv, hreflect, hm, htwist w hclass⟩

end Langlands.RealCoveringGroups
