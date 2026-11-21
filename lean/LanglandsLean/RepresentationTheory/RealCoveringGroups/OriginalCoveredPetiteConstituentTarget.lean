import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveredPetiteConstituentStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBPetiteConstituents

/-! The normalized-family comparison and the constituent deduction from the original Table 6. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule
open RealCoveringGroup RootPairing Representation Matrix CliffordAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing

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

private local instance : FiniteDimensional ℝ Lie[G] := inferInstanceAs (FiniteDimensional ℝ (V G))
private local instance : IsAlgebraicGroup G.X.left (Spec R) :=
  { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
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
set_option maxHeartbeats 5000000 in
/-- The equality holds for a prescribed normalized family on the original
cover. A change of orientation replaces a quarter-turn representative by
its inverse, which represents the same reflection. -/
theorem OriginalCoveredPetiteConstituentEquality.for_normalized_family
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (hProof : OriginalCoveredPetiteConstituentEquality G θ C B₀)
    [IsKilling ℝ Lie[G]] {nA nK : ℕ}
    [ChartedSpace (Fin nA → ℝ) A] [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    [ChartedSpace (Fin nK → ℝ) Kc] [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Kc] [CompactSpace Kc]
    {a : LieSubalgebra ℝ Lie[G]} [a.IsCartanSubalgebra]
    {hs : ContMDiff (J G) (J G) ∞ θ} {hi : ContMDiff (J G) (J G) ∞ θ.symm}
    {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]} {rot : a.root → ℝ → Kc}
    (hR : IsNormalizedRootFamily (IG := J G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C B K M θ hs hi a φ rot) :
    letI : IsTriangularizable ℝ a Lie[G] := hR.2.2.2.2.1
    let Q := IsKilling.rootSystem a
    let IK := 𝓘(ℝ, Fin nK → ℝ)
    ∃ (w : W ≃* Q.weylGroup) (v : a.root → ↥N),
      (∀ α, (v α : E) = (rot α (Real.pi / 2) : E)) ∧
      (∀ α, w (QuotientGroup.mk (v α)) = weylGroup.ofIdx Q α) ∧
      ∀ (b : Q.Base) (δ : FDRep ℂ Mc), (preimageCover C M).IsGenuine δ.ρ →
        IsPseudosphericalMType hR δ.ρ →
        ∃ (κ : Representation ℂ Kc δ)
          (hκ : IsSmoothFiniteRepresentation (I := IK) inferInstance κ)
          (hδ : κ.comp (coveredCartanInclusion hR) = δ.ρ),
          HasRepresentationLevelAtMost _ κ hκ (compactRootVectors hR) (1 / 2) ∧
            petiteWeylConstituents (IK := IK) Ac Kc (compactRootVectors hR) δ.ρ hδ =
              petiteIrreducibleWeylTypes Ac Kc Q b w := by
  classical
  obtain ⟨nA₁, nK₁, cA₁, cK₁, hLA₁, hLK₁, _, hSimple, a₁, ha₁, hs₁, hi₁,
    φ₁, rot₁, hR₁, w, v₁, hv₁, hw₁, hEq⟩ := hProof
  letI := cA₁
  letI := cK₁
  letI := hLA₁
  letI := hLK₁
  letI := ha₁
  let hNeg := negates_original_splitCartan_lie G ϑ hϑ θ hθ hc B₀ hG hB hs hi hR.2.2.2.1
  have hCartan : a = a₁ := IsSubgroupLieAlgebra.eq_of_same_subgroup hR.2.2.2.1 hR₁.2.2.2.1
  subst a₁
  letI := hR.2.2.2.2.1
  let Q := IsKilling.rootSystem a
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let IK₁ := 𝓘(ℝ, Fin nK₁ → ℝ)
  have hRot := original_normalized_rotations_eq_or_reverse G θ C B₀ hNeg hR₁ hR
  have hLift (α : a.root) : ∃ v : ↥N, (v : E) = (rot α (Real.pi / 2) : E) ∧
      w (QuotientGroup.mk v) = weylGroup.ofIdx Q α := by
    rcases hRot α with hSame | hOpposite
    · refine ⟨v₁ α, ?_, hw₁ α⟩
      rw [hv₁ α, hSame (Real.pi / 2)]
    · refine ⟨(v₁ α)⁻¹, ?_, ?_⟩
      · change ((v₁ α : E)⁻¹) = (rot α (Real.pi / 2) : E)
        rw [hv₁ α, hOpposite (Real.pi / 2), (hR₁.2.2.2.2.2 α).2.1.map_neg] <;> rfl
      · rw [QuotientGroup.mk_inv, map_inv, hw₁, weylGroup.ofIdx_inv_eq]
  choose v hv hw using hLift
  refine ⟨w, v, hv, hw, ?_⟩
  intro b δ hg hps
  have hps₁ := (isPseudosphericalMType_iff_of_normalizedRootFamilies
    C B θ hs hi hNeg hR hR₁ δ.ρ).mp hps
  obtain ⟨⟨κ₁, hκ₁, hδ₁, hLevel₁⟩, hClasses₁⟩ := hEq b δ hg hps₁
  let j := MonoidHom.id Kc
  have hj : ContMDiff IK IK₁ ∞ (j : Kc → Kc) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom j continuous_id
  have hj₁ : ContMDiff IK₁ IK ∞ (j : Kc → Kc) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom j continuous_id
  let κ := κ₁.comp j
  let hκ := hκ₁.comp j hj
  have hκEq : κ = κ₁ := MonoidHom.comp_id κ₁
  have hInc : coveredCartanInclusion hR = coveredCartanInclusion hR₁ :=
    MonoidHom.ext fun x ↦ Subtype.ext rfl
  have hδ : κ.comp (coveredCartanInclusion hR) = δ.ρ := by rw [hκEq, hInc, hδ₁]
  have hSm₁ (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IK₁ ∞ (rot₁ α) := (hR₁.2.2.2.2.2 α).2.1.1
  have hSm (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IK ∞ (rot α) := (hR.2.2.2.2.2 α).2.1.1
  have h₀₁ (α : a.root) : rot₁ α 0 = 1 := (hR₁.2.2.2.2.2 α).2.1.2.1
  have h₀ (α : a.root) : rot α 0 = 1 := (hR.2.2.2.2.2 α).2.1.2.1
  have hLevel := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    (inferInstance : Module.Finite ℂ δ) κ₁ hκ₁ j hj id rot₁ rot hSm₁ hSm h₀₁ h₀ hRot (1 / 2) hLevel₁
  have hCharts := petiteWeylConstituents_eq_of_smooth_identity_of_signed_rotations
    (I := IK₁) (I' := IK) Ac Kc δ.ρ hδ₁ hj₁ hj rot₁ rot h₀₁ h₀ hSm₁ hSm hRot
  have hInd : Representation.Equiv κ κ₁ := by
    rw [hκEq]
    exact Representation.Equiv.refl _
  have hInducing := petiteWeylConstituents_eq_of_inducing_equiv Ac Kc (compactRootVectors hR) hδ hδ₁ hInd
  exact ⟨κ, hκ, hδ, hLevel, hInducing.trans (hCharts.symm.trans (hClasses₁ κ₁ hκ₁ hδ₁ hLevel₁))⟩

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- The constituent equality for a prescribed Weyl identification and
pseudospherical compact extension. The quarter turns determine the Weyl
identification, and Proposition 5.2 determines the extension. -/
theorem OriginalCoveredPetiteConstituentEquality.for_prescribed_weyl
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (hProof : OriginalCoveredPetiteConstituentEquality G θ C B₀)
    [IsKilling ℝ Lie[G]] {nA nK : ℕ}
    [ChartedSpace (Fin nA → ℝ) A] [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    [ChartedSpace (Fin nK → ℝ) Kc] [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Kc] [CompactSpace Kc]
    {a : LieSubalgebra ℝ Lie[G]} [a.IsCartanSubalgebra]
    {hs : ContMDiff (J G) (J G) ∞ θ} {hi : ContMDiff (J G) (J G) ∞ θ.symm}
    {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]} {rot : a.root → ℝ → Kc}
    (hR : IsNormalizedRootFamily (IG := J G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C B K M θ hs hi a φ rot) :
    letI : IsTriangularizable ℝ a Lie[G] := hR.2.2.2.2.1
    let Q := IsKilling.rootSystem a
    let IK := 𝓘(ℝ, Fin nK → ℝ)
    ∀ (b : Q.Base) (w : W ≃* Q.weylGroup) (v : a.root → ↥N),
      (∀ α, (v α : E) = (rot α (Real.pi / 2) : E)) →
      (∀ α, w (QuotientGroup.mk (v α)) = weylGroup.ofIdx Q α) →
      ∀ (δ : FDRep ℂ Mc), (preimageCover C M).IsGenuine δ.ρ → IsPseudosphericalMType hR δ.ρ →
        ∀ (κ : Representation ℂ Kc δ)
          (hκ : IsSmoothFiniteRepresentation (I := IK) inferInstance κ)
          (hδ : κ.comp (coveredCartanInclusion hR) = δ.ρ),
          HasRepresentationLevelAtMost _ κ hκ (compactRootVectors hR) (1 / 2) →
          petiteWeylConstituents (IK := IK) Ac Kc (compactRootVectors hR) δ.ρ hδ =
            petiteIrreducibleWeylTypes Ac Kc Q b w := by
  intro Q IK b w v hv hw δ hg hps κ hκ hδ hLevel
  letI := hR.2.2.2.2.1
  obtain ⟨w₀, v₀, hv₀, hw₀, hClasses⟩ := OriginalCoveredPetiteConstituentEquality.for_normalized_family
    G ϑ hϑ θ hθ hc C B₀ hG hB hProof hR
  have hWeyl : w = w₀ := by
    have hinv := weylMulEquiv_eq_of_simple_reflections Q b (f := w.symm) (g := w₀.symm) (by
      intro i
      have hTurn : v i = v₀ i := Subtype.ext ((hv i).trans (hv₀ i).symm)
      calc
        w.symm (weylGroup.ofIdx Q i) = QuotientGroup.mk (v i) := w.symm_apply_eq.mpr (hw i).symm
        _ = QuotientGroup.mk (v₀ i) := congrArg QuotientGroup.mk hTurn
        _ = w₀.symm (weylGroup.ofIdx Q i) := (w₀.symm_apply_eq.mpr (hw₀ i).symm).symm)
    exact congrArg MulEquiv.symm hinv
  obtain ⟨κ₀, hκ₀, hδ₀, hLevel₀, hEq⟩ := hClasses b δ hg hps
  obtain ⟨_, _, hUnique⟩ := existsUnique_petite_inducing_extension_for_family
    G ϑ hϑ θ hθ hc C B₀ hp hG hB hR δ hps
  have hExtension : κ = κ₀ :=
    (hUnique κ ⟨hκ, hδ, hLevel⟩).trans (hUnique κ₀ ⟨hκ₀, hδ₀, hLevel₀⟩).symm
  subst κ₀
  simpa only [hWeyl] using hEq

set_option maxHeartbeats 1400000 in
/-- The multiplicity assertions of Table 6 for a prescribed normalized
family and signed permutation quotient. For each genuine pseudospherical
inducing type, the rows may use an isomorphic representative. -/
def OriginalTypeBTableSixRows {n nA nK : ℕ}
    [ChartedSpace (Fin nA → ℝ) A] [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    [ChartedSpace (Fin nK → ℝ) Kc] [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Kc] [CompactSpace Kc]
    {a : LieSubalgebra ℝ Lie[G]} [a.IsCartanSubalgebra]
    {hs : ContMDiff (J G) (J G) ∞ θ} {hi : ContMDiff (J G) (J G) ∞ θ.symm}
    {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]} {rot : a.root → ℝ → Kc}
    (hR : IsNormalizedRootFamily (IG := J G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C B K M θ hs hi a φ rot)
    (u : W ≃* SignedPermutation (Fin (n + 2))) : Prop :=
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let Z := compactRootVectors hR
  let rowAction := fun r : TypeBSpinTableSixRow (n + 1) ↦
    r.weylRepresentation.ρ.comp u.toMonoidHom
  ∀ (δ : FDRep ℂ Mc), (preimageCover C M).IsGenuine δ.ρ → IsPseudosphericalMType hR δ.ρ →
    ∃ (δTable : FDRep ℂ Mc), Nonempty (Representation.Equiv δ.ρ δTable.ρ) ∧
    ∃ (κ : Representation ℂ Kc δTable)
      (hκ : IsSmoothFiniteRepresentation (I := IK) inferInstance κ)
      (hδ : κ.comp (coveredCartanInclusion hR) = δTable.ρ),
      HasRepresentationLevelAtMost _ κ hκ Z (1 / 2) ∧
      ∃ β : TypeASpinLabel (n + 1),
        (∀ (τ : FDRep ℂ Kc) (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ),
          Representation.IsIrreducible τ.ρ → HasRepresentationLevelAtMost _ τ.ρ hτ Z 2 →
          Nontrivial (CompactMultiplicity Ac Kc δTable.ρ τ.ρ) →
          ∃ r : TypeBSpinTableSixRow (n + 1), r.inducingLabel = β ∧
            Nonempty (Representation.Equiv (compactMultiplicityRepresentation («μ» := τ.ρ) hδ) (rowAction r))) ∧
        (∀ r : TypeBSpinTableSixRow (n + 1), r.inducingLabel = β →
          ∃ (τ : FDRep ℂ Kc) (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ),
            Representation.IsIrreducible τ.ρ ∧ HasRepresentationLevelAtMost _ τ.ρ hτ Z 2 ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation («μ» := τ.ρ) hδ) (rowAction r)))

/-- Table 6 on the original cover of rank `n + 2`, together with the
identification of the same signed permutation quotient by the prescribed
quarter turns. -/
def OriginalTypeBTableSix (n : ℕ) : Prop :=
  ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A)
    (cK : ChartedSpace (Fin nK → ℝ) Kc),
    letI := cA
    letI := cK
    let IA := 𝓘(ℝ, Fin nA → ℝ)
    let IK := 𝓘(ℝ, Fin nK → ℝ)
    ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kc) (hcK : CompactSpace Kc)
      (hFin : Finite ↥(Ac ⊓ Kc)),
      letI := hLA
      letI := hLK
      letI := hcK
      letI := hFin
      ∃ hSimple : LieAlgebra.IsSimple ℝ Lie[G],
        letI := hSimple
        letI : IsKilling ℝ Lie[G] := inferInstance
        ∃ (a : LieSubalgebra ℝ Lie[G]) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (J G) (J G) ∞ θ) (hi : ContMDiff (J G) (J G) ∞ θ.symm),
          letI := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]) (rot : a.root → ℝ → Kc)
            (hR : IsNormalizedRootFamily (IG := J G) (IK := IK) (IA := IA)
              C B K M θ hs hi a φ rot),
            letI : IsTriangularizable ℝ a Lie[G] := hR.2.2.2.2.1
            let Q := IsKilling.rootSystem a
            let U := SignedPermutation (Fin (n + 2))
            ∃ u : W ≃* U,
              (∃ (b : Q.Base) (s : b.support ≃ Fin (n + 2)) (q : U ≃* Q.weylGroup) (v : a.root → ↥N),
                (∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 2) (s i) (s j)) ∧
                (∀ i : b.support, q (typeBStandardSimpleReflection (n + 1) (s i)) =
                  weylGroup.ofIdx Q i) ∧
                (∀ α, (v α : E) = (rot α (Real.pi / 2) : E)) ∧
                (∀ α, (u.trans q) (QuotientGroup.mk (v α)) = weylGroup.ofIdx Q α)) ∧
              OriginalTypeBTableSixRows G θ C B₀ hR u

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Table 6 yields the type B equality for every inducing type and every
simple base of the prescribed split Cartan. -/
theorem OriginalTypeBTableSix.constituentEquality {n : ℕ}
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (hTable : OriginalTypeBTableSix G θ C B₀ n) :
    OriginalCoveredPetiteConstituentEquality G θ C B₀ := by
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcK, hFin, hSimple, a, ha, hs, hi, φ, rot, hR,
    u, hBased, hRows⟩ := hTable
  letI := cA
  letI := cK
  letI := hLA
  letI := hLK
  letI := hcK
  letI := hFin
  letI := hSimple
  letI := ha
  letI : IsTriangularizable ℝ a Lie[G] := hR.2.2.2.2.1
  obtain ⟨b, s, q, v, hCartan, hSimpleReflections, hv, hw⟩ := hBased
  unfold OriginalTypeBTableSixRows at hRows
  let Q := IsKilling.rootSystem a
  let w := u.trans q
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcK, hSimple, a, ha, hs, hi, φ, rot, hR, w, v, hv, hw, ?_⟩
  intro b' δ hg hd
  have hExtension := existsUnique_petite_inducing_extension_for_family G ϑ hϑ θ hθ hc C B₀ hp hG hB hR δ hd
  refine ⟨hExtension.exists, ?_⟩
  intro κ hκ hδ hLevel
  letI : Representation.IsIrreducible δ.ρ := hd.1
  obtain ⟨δTable, ⟨eCartan⟩, κTable, hκTable, hδTable, hLevelTable, β, hExhaustion, hRealization⟩ :=
    hRows δ hg hd
  have eRestriction : Representation.Equiv δ.ρ (κTable.comp (coveredCartanInclusion hR)) := by
    rw [hδTable]
    exact eCartan
  obtain ⟨κOnδ, hκOnδ, eCompact, hRestrOnδ⟩ := exists_smooth_compact_extension_of_normalizerEquiv
    (coveredCartanInclusion hR) (inferInstance : Module.Finite ℂ δTable) (inferInstance : Module.Finite ℂ δ)
    κTable hκTable δ.ρ eRestriction
  have hLevelOnδ := (hasRepresentationLevelAtMost_iff_of_equiv inferInstance inferInstance
    κOnδ κTable hκOnδ hκTable eCompact (compactRootVectors hR) (1 / 2)).mpr hLevelTable
  obtain ⟨_, _, hUnique⟩ := hExtension
  have hSame : κ = κOnδ :=
    (hUnique κ ⟨hκ, hδ, hLevel⟩).trans (hUnique κOnδ ⟨hκOnδ, hRestrOnδ, hLevelOnδ⟩).symm
  have eInducing : Representation.Equiv κ κTable := by
    rw [hSame]
    exact eCompact
  letI : Representation.IsIrreducible δTable.ρ := by
    let f := IntertwiningMap.equivLinearMapAsModule δ.ρ δTable.ρ eCartan.toIntertwiningMap
    have hf : Function.Bijective f := eCartan.bijective
    exact (Representation.irreducible_iff_isSimpleModule_asModule δTable.ρ).mpr
      (IsSimpleModule.congr (LinearEquiv.ofBijective f hf).symm)
  have hEq := typeB_petiteWeylConstituents_eq_of_tableSix (compactRootVectors hR) δTable.ρ hδTable
    u Q b s hCartan q hSimpleReflections β hExhaustion hRealization
  have hInducing := petiteWeylConstituents_eq_of_inducing_equiv
    Ac Kc (compactRootVectors hR) hδ hδTable eInducing
  exact hInducing.trans (hEq.trans (petiteIrreducibleWeylTypes_base_eq Ac Kc Q b b' w))

end Langlands.RealCoveringGroups
