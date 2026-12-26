import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimplyLacedPetiteConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EndpointPeriods
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteAlgebraicSplitCartanParametrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanType
import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSymplecticExclusion
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixKilling
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveredPetiteConstituentTarget
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalTypeCPetiteConstituents

/-! Proposition 12.11 assuming Table 6 on the original type B cover. -/

noncomputable section

open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

section

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule RootPairing
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)
local notation "𝔤[" g "]" => GroupLieAlgebra (Chart g) (S ⟶ Grp.X g)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable [IsKilling ℝ 𝔤[G]] [LieAlgebra.IsSimple ℝ 𝔤[G]]
  (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
  (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (B : Subgroup (S ⟶ G.X))
  (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))

set_option quotPrecheck false
local notation "K" => cartanFixedSubgroup θ
local notation "A" => borelThetaIntersection θ B
local notation "M" => compactCartanIntersection θ B
local notation "Kc" => C.preimage K
local notation "Ac" => C.preimage A
local notation "Mc" => C.preimage M
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
local notation "W" => ↥N ⧸ Subgroup.subgroupOf Ac N

private local instance {H : Type*} [Group H] (V : FDRep ℂ H) : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance {H : Type*} [Group H] (V : FDRep ℂ H) : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

include hP hT ϑ hϑ hθ hA hc hp in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- The simply laced case of Proposition 12.11 on the original split Cartan. -/
theorem exists_original_simplyLaced_petiteWeylConstituents
    (hSL : ∀ (a : LieSubalgebra ℝ 𝔤[G]) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a 𝔤[G]]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
      (∀ x : a, mulAutDifferential θ hs hi (x : 𝔤[G]) = -(x : 𝔤[G])) → ∀ i j : a.root,
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j) :
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kc),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kc) (hcomp : CompactSpace Kc),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤[G]) (rot : a.root → ℝ → Kc)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hs hi a φ rot),
            let : IsTriangularizable ℝ a 𝔤[G] := hR.2.2.2.2.1
            let Q := IsKilling.rootSystem a
            ∃ (w : W ≃* (Q).weylGroup) (q : a.root → ↥N),
              (∀ α, (q α : E) = (rot α (Real.pi / 2) : E)) ∧
              (∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α) ∧
              ∀ (b : (Q).Base) (δ : FDRep ℂ Mc),
                (preimageCover C M).IsGenuine δ.ρ → IsPseudosphericalMType hR δ.ρ →
                ∀ (μ₀ : Representation ℂ Kc δ)
                  (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
                  (hδ : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
                  HasRepresentationLevelAtMost _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) →
                  petiteWeylConstituents Ac Kc (compactRootVectors hR) δ.ρ hδ =
                    petiteIrreducibleWeylTypes Ac Kc Q b w := by
  classical
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  letI : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (P : Grp (Over (Spec R))).X.left :=
    isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over (Spec R))).X.hom := hT.smooth
  have hData := exists_petite_parametrization_on_splitCartan_with_cartan_data
    G P hP hT ϑ hϑ θ hθ B hA hc C hp hSL
  change ∃ nA : ℕ, _ at hData
  obtain ⟨nA, nK, cA, cK, H⟩ := hData
  letI : ChartedSpace (Fin nA → ℝ) A := cA
  letI : ChartedSpace (Fin nK → ℝ) Kc := cK
  obtain ⟨hLA, hLK, hcomp, H⟩ := H
  letI := hLA
  letI := hLK
  letI := hcomp
  letI : HasCentralRadical ℝ 𝔤[G] :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  obtain ⟨a, ha, hs, hi, H⟩ := H
  letI := ha
  obtain ⟨φ, rot, hR, w, q, hq, hw, hneg, _, hparam⟩ := H
  letI := hR.2.2.2.2.1
  let Q := IsKilling.rootSystem a
  let F := Q.posRootForm ℤ
  letI : Q.IsNotG2 := Q.isNotG2_iff.mpr fun i j ↦ by
    have hl := hSL a hs hi hneg i j
    have hl' : F.form (Q.root i) (Q.root i) = F.form (Q.root j) (Q.root j) := by
      rw [← F.algebraMap_rootLength, ← F.algebraMap_rootLength, hl]
    have h := Q.pairingIn_pairingIn_mem_set_of_length_eq (B := F.toInvariantForm)
      (i := i) (j := j) hl'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
    omega
  letI : ConnectedSpace Kc :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  have hproj : ContMDiff IK (Chart G) ∞ (C.proj.comp (Kc).subtype) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ (hp.continuous.comp continuous_subtype_val)
  letI : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  obtain ⟨hf, hsq⟩ := compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA
  letI : Finite M := hf
  letI : Finite Mc := finite_preimage_of_finite C M
  have hper (α : a.root) : rot α (4 * Real.pi) = 1 := by
    let D := preimageCover C K
    have hmLift : (rot α Real.pi : E) ∈ Mc := (hR.2.2.2.2.2 α).2.2
    have hm : C.proj (rot α Real.pi : E) ∈ M := hmLift
    have hπ : D.proj (rot α Real.pi) ^ 2 = 1 := by
      apply Subtype.ext
      change C.proj (rot α Real.pi : E) ^ 2 = 1
      exact congrArg Subtype.val (hsq ⟨C.proj (rot α Real.pi : E), hm⟩)
    exact (AlgebraicDoubleCover.rotation_two_and_four_pi D (rot α)
      (hR.2.2.2.2.2 α).2.1.2.2.1 hπ).2
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hi, φ, rot, hR, w, q, hq, hw, ?_⟩
  intro b δ hg hd μ₀ hs₀ hδ hlevel
  exact petiteWeylConstituents_eq_of_genuinePetiteCompactParametrization
    hR hp hproj hneg hper b w (hparam b) δ hg hd μ₀ hs₀ hδ hlevel

end

section

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule
open RealCoveringGroup RootPairing Representation Matrix CliffordAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.ReductiveGroups Langlands.Tori

set_option quotPrecheck false

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "V" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "J" G:arg => 𝓘(ℝ, V G)
local notation "Lie[" G "]" => GroupLieAlgebra (J G) (S ⟶ Grp.X G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
  (C : AlgebraicDoubleCover (S ⟶ G.X) E)
  (B₀ : Subobject G)

attribute [local instance] finiteDimensionalGroupLieAlgebra

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- A split Cartan of the indicated type determines the simply laced,
type B, or symplectic alternative used in Proposition 12.11. -/
theorem originalCoveredPetiteCartanAlternatives_of_cartanType
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (t : TauCeti.DynkinType)
    (hScope : t.IsSimplyLaced ∨ (∃ n : ℕ, t = .B (n + 2)) ∨ (∃ n : ℕ, t = .C (n + 1)))
    (hType :
      letI : LieAlgebra.IsSimple ℝ Lie[G] :=
        isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
          (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
      letI : IsKilling ℝ Lie[G] := inferInstance
      ∃ (a₀ : LieSubalgebra ℝ Lie[G]) (ha₀ : a₀.IsCartanSubalgebra)
        (htri₀ : IsTriangularizable ℝ a₀ Lie[G])
        (hs₀ : ContMDiff (J G) (J G) ∞ θ) (hi₀ : ContMDiff (J G) (J G) ∞ θ.symm),
        letI := ha₀
        letI := htri₀
        (∀ x : a₀, mulAutDifferential θ hs₀ hi₀ (x : Lie[G]) = -(x : Lie[G])) ∧
          ∃ b₀ : (IsKilling.rootSystem a₀).Base, TauCeti.HasCartanType (IsKilling.rootSystem a₀) b₀ t) :
    letI : LieAlgebra.IsSimple ℝ Lie[G] :=
      isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
        (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
    letI : IsKilling ℝ Lie[G] := inferInstance
    ((∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
      (hs : ContMDiff (J G) (J G) ∞ θ) (hi : ContMDiff (J G) (J G) ∞ θ.symm),
      (∀ x : a, mulAutDifferential θ hs hi (x : Lie[G]) = -(x : Lie[G])) →
        ∀ i j : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j) ∨
     (∃ n : ℕ, Nonempty (typeB (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G])) ∨
     (∃ n : ℕ, Nonempty ((S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (n + 1)) ℝ))) := by
  classical
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  letI : LieAlgebra.IsSimple ℝ Lie[G] :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
      (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
  obtain ⟨a₀, ha₀, htri₀, hs₀, hi₀, hneg₀, b₀, hb₀⟩ := hType
  letI := ha₀
  letI := htri₀
  have hTypeFor (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
      (hs : ContMDiff (J G) (J G) ∞ θ) (hi : ContMDiff (J G) (J G) ∞ θ.symm)
      (hneg : ∀ x : a, mulAutDifferential θ hs hi (x : Lie[G]) = -(x : Lie[G])) :
      ∃ b : (IsKilling.rootSystem a).Base, TauCeti.HasCartanType (IsKilling.rootSystem a) b t :=
    exists_hasCartanType_of_original_antiFixedCartan G ϑ hϑ θ hθ hc hs hi a₀ a
      (fun x ↦ hneg₀ x) hneg b₀ t hb₀
  rcases hScope with hLaced | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · left
    intro a ha htri hs hi hneg i j
    letI := ha
    letI := htri
    letI : Nonempty a.root := ⟨i⟩
    obtain ⟨b, hb⟩ := hTypeFor a hs hi hneg
    exact Langlands.RootData.rootLength_eq_of_hasCartanType_isSimplyLaced
      (IsKilling.rootSystem a) b hb hLaced ((IsKilling.rootSystem a).posRootForm ℤ) i j
  · right
    left
    obtain ⟨d, _⟩ := exists_lieEquiv_typeB_map_cartan_of_hasCartanType (by omega) b₀ hb₀
    exact ⟨n, ⟨d.symm⟩⟩
  · right
    right
    exact ⟨n, nonempty_original_symplecticMulHomeomorph_of_antiFixed_cartan_type
      G ϑ hϑ θ hθ hc C hp hG B₀ hB (by omega) (by
        intro a _ _ _ hs hi hneg
        exact hTypeFor a hs hi hneg)⟩

end

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule
open RealCoveringGroup RootPairing Representation Matrix CliffordAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.ReductiveGroups Langlands.Tori

set_option quotPrecheck false

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "V" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "J" G:arg => 𝓘(ℝ, V G)
local notation "Lie[" G "]" => GroupLieAlgebra (J G) (S ⟶ Grp.X G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
  (C : AlgebraicDoubleCover (S ⟶ G.X) E)
  (B₀ : Subobject G)

attribute [local instance] finiteDimensionalGroupLieAlgebra
private local instance {H : Type*} [Group H] (δ : FDRep ℂ H) : Module ℝ δ :=
  Module.restrictScalars ℝ ℂ δ
private local instance {H : Type*} [Group H] (δ : FDRep ℂ H) : IsScalarTower ℝ ℂ δ :=
  IsScalarTower.restrictScalars ℝ ℂ δ

local notation "B" => subgroupSchemePoints G B₀ S
local notation "A" => borelThetaIntersection θ B
local notation "M" => compactCartanIntersection θ B
local notation "K" => cartanFixedSubgroup θ
local notation "Ac" => C.preimage A
local notation "Mc" => C.preimage M
local notation "Kc" => C.preimage K
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
local notation "W" => ↥N ⧸ (Ac).subgroupOf N

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Proposition 11.1, Lemma 12.5, and Table 6 give the genuine constituent
equality on the prescribed Borel. -/
theorem originalCoveredPetiteConstituentEquality_of_classical_or_simplyLaced
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (hTypeB : ∀ n : ℕ, (typeB (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) →
      OriginalCoveredPetiteConstituentEquality G θ C B₀) :
    letI : LieAlgebra.IsSimple ℝ Lie[G] :=
      isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
        (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
    letI : IsKilling ℝ Lie[G] := inferInstance
    ((∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
      (hs : ContMDiff (J G) (J G) ∞ θ) (hi : ContMDiff (J G) (J G) ∞ θ.symm),
      (∀ x : a, mulAutDifferential θ hs hi (x : Lie[G]) = -(x : Lie[G])) →
        ∀ i j : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j) ∨
     (∃ n : ℕ, Nonempty (typeB (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G])) ∨
     (∃ n : ℕ, Nonempty ((S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (n + 1)) ℝ))) →
    OriginalCoveredPetiteConstituentEquality G θ C B₀ := by
  intro ht
  classical
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  letI : LieAlgebra.IsSimple ℝ Lie[G] :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
      (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
  let hSimple : LieAlgebra.IsSimple ℝ Lie[G] := inferInstance
  unfold OriginalCoveredPetiteConstituentEquality
  rcases ht with hSL | ⟨n, ⟨eB⟩⟩ | ⟨n, ⟨eSp⟩⟩
  · obtain ⟨P, hP, hT, hPB, hPθ⟩ := exists_original_compatible_splitMaximalTorus G
      (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple)
      (show HasSplitMaximalTorus ℝ ℂ G from hG.hasSplitMaximalTorus)
      B₀ hB ϑ hϑ θ hθ hc
    have hA : A = subgroupSchemePoints G P S :=
      borelThetaIntersection_geometricBorel_eq_stable_splitTorus G P B₀ hP hT hB hPB ϑ hϑ θ hθ hc hPθ
    obtain ⟨nA, nK, cA, cK, hData⟩ :=
      exists_original_simplyLaced_petiteWeylConstituents G P hP hT ϑ hϑ θ hθ B hA hc C hp hSL
    letI := cA
    letI := cK
    obtain ⟨hA', hK', hcomp, hCartanData⟩ := hData
    letI := hA'
    letI := hK'
    letI := hcomp
    obtain ⟨a, ha, hs, hi, hRootData⟩ := hCartanData
    letI := ha
    obtain ⟨φ, rot, hR, w, v, hv, hw, hEq⟩ := hRootData
    letI := hR.2.2.2.2.1
    refine ⟨nA, nK, cA, cK, hA', hK', hcomp, hSimple, a, ha, hs, hi, φ, rot, hR, w, v, hv, hw, ?_⟩
    intro b δ hg hd
    exact ⟨(existsUnique_petite_inducing_extension_for_family G ϑ hϑ θ hθ hc C B₀ hp hG hB hR δ hd).exists,
      hEq b δ hg hd⟩
  · exact hTypeB n eB
  · exact exists_original_typeC_petiteWeylConstituents G C hp hG ϑ hϑ θ hθ hc B₀ hB n eSp

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The genuine constituent equality when one splitting Cartan negated
by the involution has classical or simply laced type. -/
theorem originalCoveredPetiteConstituentEquality_of_cartanType
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (hTypeB : ∀ n : ℕ, (typeB (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) →
      OriginalCoveredPetiteConstituentEquality G θ C B₀)
    (t : TauCeti.DynkinType)
    (hScope : t.IsSimplyLaced ∨ (∃ n : ℕ, t = .B (n + 2)) ∨ (∃ n : ℕ, t = .C (n + 1)))
    (hType :
      letI : LieAlgebra.IsSimple ℝ Lie[G] :=
        isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
          (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
      letI : IsKilling ℝ Lie[G] := inferInstance
      ∃ (a₀ : LieSubalgebra ℝ Lie[G]) (ha₀ : a₀.IsCartanSubalgebra)
        (htri₀ : IsTriangularizable ℝ a₀ Lie[G])
        (hs₀ : ContMDiff (J G) (J G) ∞ θ) (hi₀ : ContMDiff (J G) (J G) ∞ θ.symm),
        letI := ha₀
        letI := htri₀
        (∀ x : a₀, mulAutDifferential θ hs₀ hi₀ (x : Lie[G]) = -(x : Lie[G])) ∧
          ∃ b₀ : (IsKilling.rootSystem a₀).Base, TauCeti.HasCartanType (IsKilling.rootSystem a₀) b₀ t) :
    OriginalCoveredPetiteConstituentEquality G θ C B₀ := by
  exact originalCoveredPetiteConstituentEquality_of_classical_or_simplyLaced
    G ϑ hϑ θ hθ hc C B₀ hp hG hB hTypeB
    (originalCoveredPetiteCartanAlternatives_of_cartanType G ϑ hϑ θ hθ hc C B₀ hp hG hB t hScope hType)

end Langlands.RealCoveringGroups
