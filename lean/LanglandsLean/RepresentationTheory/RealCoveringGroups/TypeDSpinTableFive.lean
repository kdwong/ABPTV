import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinWeylRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASpinLabels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorPrescribedWeights

/-! # Genuine petite compact types in covering even orthogonal signature -/

noncomputable section

open CategoryTheory LieAlgebra LieModule RealCoveringGroup Representation RootPairing
open scoped ContDiff Manifold MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

/-- The factor through which the genuine inducing representation acts. -/
inductive TypeDSpinFactor
  | left
  | right
  deriving DecidableEq

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)

/-- A table entry is determined by its genuine inducing factor and
chirality, and by its Weyl representation. -/
structure TypeDSpinTableFiveEntry (n : ℕ) where
  spinFactor : TypeDSpinFactor
  inducingChirality : TypeASpinLabel n
  weylRow : TypeDSpinWeylRows n

/-- The exterior degree, or the length of the second row of the
partition for a single-factor compact type. -/
def TypeDSpinWeylRows.degree : TypeDSpinWeylRows n → ℕ
  | .twoRow k => k.val
  | .exterior k _ => k
  | .middle _ _ => r

/-- The last coordinate in the genuine compact factor has its sign
reversed in odd degree in even dimension. -/
def TypeDSpinTableFiveEntry.spinLastNegative (x : TypeDSpinTableFiveEntry n) : Bool :=
  typeAPetiteLastNegative x.inducingChirality x.weylRow.degree

/-- In a middle exterior row the Hodge sign is the product of the
normalized signed subset label and the spin sign. -/
def TypeDSpinTableFiveEntry.exteriorLastNegative (x : TypeDSpinTableFiveEntry n) : Bool :=
  match x.weylRow with
  | .middle _ negative => Bool.xor negative x.spinLastNegative
  | _ => false

/-- Twice the highest weight in the factor with genuine scalar action.
The single-factor row has first coordinates of magnitude three, while
the exterior row has a spin highest weight. -/
def TypeDSpinTableFiveEntry.spinDoubledHighestWeight (x : TypeDSpinTableFiveEntry n) : Fin r → ℤ :=
  typeAGenuinePetiteDoubledWeight r
    (match x.weylRow with | .twoRow k => k.val | _ => 0) x.spinLastNegative

/-- The highest weight in the other factor. Its Hodge sign is effective
only at middle degree. -/
def TypeDSpinTableFiveEntry.exteriorHighestWeight (x : TypeDSpinTableFiveEntry n) : Fin r → ℤ :=
  orthogonalExteriorHighestWeight
    (match x.weylRow with | .twoRow _ => 0 | _ => x.weylRow.degree) x.exteriorLastNegative

section Exhaustion

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : AlgebraicDoubleCover G E} {B : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local notation "K̃[" c "," t "]" =>
  AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)
local notation "Ã[" c "," t "," b "]" =>
  AlgebraicDoubleCover.preimage c (borelThetaIntersection t b)
local notation "Ñ[" c "," t "," b "]" =>
  (K̃[c,t] ⊓ Subgroup.normalizer (Ã[c,t,b] : Set E) : Subgroup E)
local notation "D̃[" c "," t "," b "]" => Subgroup.subgroupOf Ã[c,t,b] Ñ[c,t,b]

variable [ChartedSpace HK K̃[C,θ]] [LieGroup IK ∞ K̃[C,θ]]
  [IK.Boundaryless] [BoundarylessManifold IK K̃[C,θ]] [CompactSpace K̃[C,θ]] [ConnectedSpace K̃[C,θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

private local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

private local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] [(IsKilling.rootSystem a).IsNotG2]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {γ : a.root → ℝ → K̃[C,θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ γ)

local notation "Q[" a "]" => IsKilling.rootSystem a
local notation "W" => evenSignedPermutation (ι := J)
local notation "iM[" h "]" => coveredCartanInclusion h
local notation "iN[" c "," t "," b "]" =>
  Subgroup.inclusion (inf_le_left : Ñ[c,t,b] ≤ K̃[c,t])

private local instance {H : Type*} [Group H] (F : FDRep ℂ H) : Module ℝ F :=
  Module.restrictScalars ℝ ℂ F
private local instance {H : Type*} [Group H] (F : FDRep ℂ H) : IsScalarTower ℝ ℂ F :=
  IsScalarTower.restrictScalars ℝ ℂ F

/-- The smooth genuine petite compact types for the original root curves. -/
def typeDSpinPetiteCompactObjects : ObjectProperty (FDRep ℂ K̃[C,θ]) := fun μ ↦
  (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ.ρ ∧
  IsIrreducible μ.ρ ∧
  ∃ hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ,
    HasRepresentationLevelAtMost _ μ.ρ hs (compactRootVectors hR) 2

set_option quotPrecheck false in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalizer restrictions of the table representatives exhaust
the compact classes. This is the class comparison in Proposition 11.1,
with the actual Cartan denominator and the actual Weyl action. -/
theorem typeDSpinTableFive_exhaustion
    (hn : 2 ≤ n) (b : (Q[a]).Base) (w : (Ñ[C,θ,B] ⧸ D̃[C,θ,B]) ≃* (Q[a]).weylGroup) (q : W ≃* (Q[a]).weylGroup)
    (hP : GenuinePetiteCompactParametrization hR b w)
    (hTriple : ∀ (ξ : FDRep ℂ (Q[a]).weylGroup), IsIrreducible ξ.ρ → IsPetiteWeylRepresentation Q[a] b ξ.ρ →
      ExcludesTripleSign ((ξ.ρ.comp q.toMonoidHom).comp (evenSignedUnsigned (I := J))))
    (shape : ∀ (δ : (genuinePseudosphericalCartanRepresentations hR).FullSubcategory)
      (_ : TypeDSpinWeylRows n) (_ : (typeDSpinPetiteCompactObjects hR).FullSubcategory),
      Representation ℂ K̃[C,θ] δ.obj → Prop)
    (hRows : ∀ (δ : (genuinePseudosphericalCartanRepresentations hR).FullSubcategory)
      (row : TypeDSpinWeylRows n),
      ∃ (μ : (typeDSpinPetiteCompactObjects hR).FullSubcategory)
        (μ₀ : Representation ℂ K̃[C,θ] δ.obj)
        (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀),
        μ₀.comp iM[hR] = δ.obj.ρ ∧
        HasRepresentationLevelAtMost _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) ∧
        shape δ row μ μ₀ ∧
        Nonempty (Representation.Equiv
          (normalizerTensorRepresentation D̃[C,θ,B] (μ₀.comp iN[C,θ,B])
            ((typeDSpinWeylFDRep row).ρ.comp (w.trans q.symm).toMonoidHom)) (μ.obj.ρ.comp iN[C,θ,B]))) :
    ∀ μ : (typeDSpinPetiteCompactObjects hR).FullSubcategory,
      ∃ (δ : (genuinePseudosphericalCartanRepresentations hR).FullSubcategory)
        (row : TypeDSpinWeylRows n) (ν : (typeDSpinPetiteCompactObjects hR).FullSubcategory)
        (ν₀ : Representation ℂ K̃[C,θ] δ.obj)
        (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance ν₀),
        Nonempty (μ ≅ ν) ∧ ν₀.comp iM[hR] = δ.obj.ρ ∧
        HasRepresentationLevelAtMost _ ν₀ hs₀ (compactRootVectors hR) (1 / 2) ∧
        shape δ row ν ν₀ ∧
        Nonempty (Representation.Equiv
          (normalizerTensorRepresentation D̃[C,θ,B] (ν₀.comp iN[C,θ,B])
            ((typeDSpinWeylFDRep row).ρ.comp (w.trans q.symm).toMonoidHom)) (ν.obj.ρ.comp iN[C,θ,B])) := by
  classical
  change ∃ _, _ at hP
  obtain ⟨F, hF, _, hc⟩ := hP
  intro μ
  obtain ⟨δ, ξ, μ₀, hm, hδ, hl, ⟨T⟩⟩ := hF μ
  letI : IsIrreducible ξ.obj.ρ := ξ.property.1
  letI : IsIrreducible (ξ.obj.ρ.comp q.toMonoidHom) :=
    (irreducible_comp_surjective_iff q.toMonoidHom q.surjective _).mpr inferInstance
  obtain ⟨row, ⟨U⟩⟩ := exists_typeDSpinWeylRow hn (ξ.obj.ρ.comp q.toMonoidHom)
    (hTriple ξ.obj ξ.property.1 ξ.property.2)
  obtain ⟨ν, ν₀, hs₀, hν, hlν, hShape, ⟨R⟩⟩ := hRows δ row
  let ρ := (typeDSpinWeylFDRep row).ρ
  let S := typeDSpinWeylFDRep_selfDual row
  let G : Representation.Equiv ((Representation.dual ξ.obj.ρ).comp w.toMonoidHom)
      (ρ.comp (w.trans q.symm).toMonoidHom) := by
    let V := Classical.choice (nonempty_dual_representationEquiv U.symm)
    let V' : Representation.Equiv
        ((Representation.dual ξ.obj.ρ).comp q.toMonoidHom) (Representation.dual ρ) :=
      (dual_comp_mulEquiv q ξ.obj.ρ) ▸ V
    let A := V'.trans S.symm
    refine Representation.Equiv.mk A.toLinearEquiv fun g ↦ ?_
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
      q.apply_symm_apply] using A.isIntertwining' (q.symm (w g))
  let Tν := (normalizerTensorEquiv D̃[C,θ,B] (ν₀.comp iN[C,θ,B]) G).trans R
  have hF₁ := (hc μ δ ξ μ₀ hm hδ hl ⟨T⟩).1
  have hF₂ := (hc ν δ ξ ν₀ hs₀ hν hlν ⟨Tν⟩).1
  have he := F.injective (hF₁.trans hF₂.symm)
  exact ⟨δ, row, ν, ν₀, hs₀, Quotient.exact he, hν, hlν, hShape, ⟨R⟩⟩

end Exhaustion

end Langlands.RealCoveringGroups
