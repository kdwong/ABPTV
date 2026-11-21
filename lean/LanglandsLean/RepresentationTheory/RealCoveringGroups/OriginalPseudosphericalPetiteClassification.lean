import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearPseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterPetiteClassification

/-! # The original pseudospherical petite assertions from the spherical case -/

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

local instance originalPseudosphericalPetiteTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance originalPseudosphericalPetiteFinite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

variable {Rts X Y : Type*} [Fintype Rts]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (Q : RootPairing Rts ℝ X Y) [Q.IsRootSystem] [Q.IsCrystallographic] [Q.IsReduced]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5300000 in
set_option synthInstance.maxHeartbeats 185000 in
/-- For the original split linear group, both spherical assertions
transfer to every pseudospherical character under the same Weyl identification.

Blueprint: unitary_shimura.petite_type_sets
-/
theorem original_pseudospherical_petiteClassification_of_spherical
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
                  let Z := fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (rot α) (hr α).2.1
                  let iM := Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
                  ∃ m : a.root → ↥(A ⊓ K),
                    (∀ α, (m α).val = cocharacterRealMap (c α ≫ P.arrow) (-1)) ∧
                    ∀ (w : N ⧸ A.subgroupOf N ≃* Q.weylGroup),
                      (∀ b : Q.Base, SphericalPetiteClassification Q b A K Z w) →
                      ∀ δ : ↥(A ⊓ K) →* ℂˣ, (∀ α, (δ (m α) : ℂ) ≠ -1) →
                        ∃ (κ : K →* ℂˣ) (hκ : κ.comp iM = δ),
                          let δR := scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                          let μ₀ := scalarCharacterTwist κ (1 : Representation ℂ K ℂ)
                          let hδ : μ₀.comp iM = δR := by
                            change scalarCharacterTwist (κ.comp iM) (1 : Representation ℂ ↥(A ⊓ K) ℂ) =
                              scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                            rw [hκ]
                          ∀ b : Q.Base, PetiteWeylClassification Q b A K Z w hδ := by
  classical
  intro T _ _ _ t K A a _ _ eA heA ha hab φ hφ rot hr f hf hdf χ _ hχ hχall hdχ c hdc N Z iM
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
  let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
  let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
  let : C.Normal := connectedComponentOfOne_normal _
  let q := QuotientGroup.mk' C
  obtain ⟨_, _, _, _, m, hm, hchar, _⟩ :=
    original_linear_pseudospherical_types.{_, _, 0} G P θ (IK := 𝓘(ℝ, V)) hP hT
      ϑ hϑ hθ hc hs hi hK a eA heA ha hab φ rot hφ hr f hf hdf χ hχ hχall hdχ c hdc
  let e : ↥(A ⊓ K) ≃* ↥(K ⊓ A) := MulEquiv.subgroupCongr (inf_comm A K)
  refine ⟨fun α ↦ e.symm (m α), hm, ?_⟩
  intro w hclass δ hallowed
  let δ' := δ.comp e.symm.toMonoidHom
  obtain ⟨κC, hκC, _⟩ := (hchar δ').2.2.mp hallowed
  let κ := κC.comp (q.comp K.subtype)
  have hκ : κ.comp iM = δ := by
    apply MonoidHom.ext
    intro x
    have h := DFunLike.congr_fun hκC (e x)
    change κ (iM x) = δ (e.symm (e x)) at h
    rwa [e.symm_apply_apply] at h
  let L := C.comap K.subtype
  have hL : L ≤ κ.ker := by
    intro k hk
    have hh : q k.val = 1 := (QuotientGroup.eq_one_iff _).mpr hk
    change κC (q k.val) = 1
    rw [hh, map_one]
  have hopen : IsOpen (κ.ker : Set K) :=
    Subgroup.isOpen_mono hL (isOpen_connectedComponent.preimage continuous_subtype_val)
  refine ⟨κ, hκ, ?_⟩
  intro _ _ _ b
  have transfer (ε : ↥(A ⊓ K) →* ℂˣ) (hε : κ.comp iM = ε) :
      PetiteWeylClassification Q b A K Z w
        (show (scalarCharacterTwist κ (1 : Representation ℂ K ℂ)).comp iM =
          scalarCharacterTwist ε (1 : Representation ℂ ↥(A ⊓ K) ℂ) by
            change scalarCharacterTwist (κ.comp iM) (1 : Representation ℂ ↥(A ⊓ K) ℂ) =
              scalarCharacterTwist ε (1 : Representation ℂ ↥(A ⊓ K) ℂ)
            rw [hε]) := by
    subst ε
    exact petiteWeylClassification_of_openKernel Q b A K Z w κ hopen (hclass b)
  exact transfer δ hκ

end Langlands.RealCoveringGroups
