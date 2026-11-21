import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRotationIdentityComponent

/-! # The prescribed representatives in the compact type B identity component -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ G.X)
local instance typeBOriginalRotationTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance typeBOriginalRotationFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6800000 in
/-- For the original split type B group, the normalizer quotient on its
real and compact identity components is identified with the root Weyl
group. The representatives are the original prescribed quarter rotations
for every root.

Blueprint: unitary_shimura.orthogonal_quarter_turn_weyl
-/
theorem exists_typeBOriginalCompactWeylEquiv_on_prescribedQuarterTurns
    [IsKilling ℝ 𝔤] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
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
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    {n : ℕ} (e₀ : typeB (Fin (n + 1)) ℝ ≃ₗ⁅ℝ⁆ 𝔤) :
    let T₀ := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T₀.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T₀.X.hom := hT.smooth
    let t : (Sℝ ⟶ T₀.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    let : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace V K
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let K₀ := Subgroup.connectedComponentOfOne K
    let A := (subgroupSchemePoints G P Sℝ).comap C.subtype
    ∀ (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤],
      (LieGroups.homLieDifferential (I := Iₐ T₀) (J := Iₐ G) t).toLinearMap.range = a.toSubmodule →
      (∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤)) →
      ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤),
        (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := 𝓘(ℝ, V)) a K.subtype θ hs hi α (φ α)) →
        ∀ (rot : a.root → ℝ → K),
          (∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := 𝓘(ℝ, V)) K.subtype (φ α) (rot α)) →
          ∃ j : K₀ →* C, (∀ k : K₀, (j k).val = k.val.val) ∧
            let L := j.range ⊓ Subgroup.normalizer (A : Set C)
            let Q := IsKilling.rootSystem a
            ∃ (w : L ⧸ A.subgroupOf L ≃* Q.weylGroup) (v : a.root → L),
              (∀ α, (v α).val.val = (rot α (Real.pi / 2)).val) ∧
              ∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q α := by
  classical
  intro T₀ _ _ _ t K _ _ C _ _ K₀ A a _ _ ht ha φ hφ rot hγ
  let : IsKilling ℝ (typeB (Fin (n + 1)) ℝ) := isKilling_of_equiv e₀.symm
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (Iₐ G) (Iₐ G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  have hCs : Function.Surjective
      (LieGroups.homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype) :=
    (hC.mfderivToContinuousLinearEquiv (by simp) 1).surjective
  obtain ⟨f, hf, d, x, u, hform, hd, hθd, hx, hu⟩ :=
    exists_typeBMatrixHom_on_originalIdentityComponent G ϑ hϑ θ hθ hc hs hi
      (Nat.succ_pos n) e₀ a ha
  obtain ⟨j, c, _, _, hj, _, _, _, hblock, hmem, hdir, q, hq⟩ :=
    exists_typeBCompactWeylEquiv_on_originalIdentityComponent G θ hs hi hK P hP hT
      (Nat.succ_pos n) a ht f hf d x hform hd hθd hx
  have lift (α : a.root) : ∃ k : K₀, k.val = rot α (Real.pi / 2) := by
    obtain ⟨rot₀, hγ₀, _⟩ := (hγ α).exists_identityComponent
    exact ⟨rot₀ (Real.pi / 2), hγ₀ (Real.pi / 2)⟩
  choose k hk using lift
  have hk' (α : a.root) : C.subtype (j (k α)) = K.subtype (rot α (Real.pi / 2)) := by
    change (j (k α)).val = (rot α (Real.pi / 2)).val
    rw [hj, hk]
  obtain ⟨w, v, hv, hw⟩ :=
    exists_typeB_prescribedQuarter_weylEquiv_of_projection K.subtype a θ hs hi ha φ hφ rot hγ
      d x hx u hu C.subtype hC.contMDiff Subtype.val_injective hCs f hf hd A hmem hdir
      j c hblock k hk' q hq
  refine ⟨j, hj, q.trans w, v, fun α ↦ ?_, hw⟩
  exact (congrArg Subtype.val (hv α)).trans (hk' α)

end Langlands.RealCoveringGroups
