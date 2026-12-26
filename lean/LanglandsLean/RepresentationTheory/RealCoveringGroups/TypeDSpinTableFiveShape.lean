import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteEvenSigned
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedSubsetDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoRowRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASpinLabels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorPrescribedWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDExteriorHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorConsecutivePlaneProducts
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFour

/-! # Compact factors of the representations in Table 5 -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open CategoryTheory Representation
open scoped Classical

/-- The type D Weyl rows use the smaller of two complementary subset
degrees. In middle degree the label records the sign after multiplication
of the complement operator by $(-1)^k$. -/
inductive TypeDSpinWeylRows (n : ℕ)
  | twoRow (k : Fin ((n + 1) / 2 + 1))
  | exterior (k : ℕ) (hk : 2 * k < n + 1)
  | middle (h : Even (n + 1)) (negative : Bool)

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "W" => evenSignedPermutation (ι := J)

theorem typeDSpin_middleDegree (h : Even (n + 1)) : 2 * r = Fintype.card J := by
  obtain ⟨m, hm⟩ := h
  rw [Fintype.card_fin]
  omega

/-- The actual Weyl representation of a row of the covering type D table. -/
def typeDSpinWeylFDRep : TypeDSpinWeylRows n → FDRep ℂ W
  | .twoRow k => FDRep.of ((typeATwoRowFDRep n k.val).ρ.comp
      (SemidirectProduct.rightHom.comp (W).subtype))
  | .exterior k _ => FDRep.of ((signedSubsetRepresentation k).comp (W).subtype)
  | .middle h neg => FDRep.of ((evenSignedSubsetEigenspace r (typeDSpin_middleDegree h)
      ((-1 : ℂ) ^ r * if neg then -1 else 1)).toRepresentation)

/-- Complementation identifies the two complementary exterior degrees
after restriction to the even signed group. -/
def evenSignedSubsetComplementEquiv (k l : ℕ) (h : k + l = Fintype.card J) :
    Representation.Equiv ((signedSubsetRepresentation k).comp (W).subtype)
      ((signedSubsetRepresentation l).comp (W).subtype) := by
  let E := subsetComplementLinearEquiv k l h
  refine Representation.Equiv.mk E fun g ↦ ?_
  apply LinearMap.ext
  intro f
  change E (signedSubsetRepresentation k g.val f) = signedSubsetRepresentation l g.val (E f)
  rw [subsetComplementLinearEquiv_sign_equivariant,
    show totalCoordinateSign g.val = 1 from g.property, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- In rank at least three, exclusion of the triple sign limits an
irreducible even signed representation to the Weyl rows of Table 5. -/
theorem exists_typeDSpinWeylRow (hn : 2 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ W V)
    [IsIrreducible ρ] (h : ExcludesTripleSign (ρ.comp (evenSignedUnsigned (I := J)))) :
    ∃ a : TypeDSpinWeylRows n, Nonempty (Representation.Equiv ρ (typeDSpinWeylFDRep a).ρ) := by
  classical
  let i : Fin 3 ↪ J := Fin.castLEEmb (by omega)
  rcases evenSignedPermutation_trivial_or_twoRow_or_subset_of_card ρ i h with
    h₁ | ⟨l, hl, h₂⟩ | ⟨k, hk, h₃⟩
  · exact ⟨.twoRow ⟨0, by omega⟩, h₁⟩
  · rw [Fintype.card_fin] at hl
    exact ⟨.twoRow ⟨l + 1, by omega⟩, h₂⟩
  · rcases h₃ with ⟨hneq, ⟨e⟩⟩ | ⟨hmid, c, hc, ⟨e⟩⟩
    · rw [Fintype.card_fin] at hk hneq
      by_cases hlt : 2 * k < n + 1
      · exact ⟨.exterior k hlt, ⟨e⟩⟩
      · let l := n + 1 - k
        have hl : 2 * l < n + 1 := by dsimp only [l]; omega
        have hs : k + l = Fintype.card J := by rw [Fintype.card_fin]; dsimp only [l]; omega
        exact ⟨.exterior l hl, ⟨e.trans (evenSignedSubsetComplementEquiv k l hs)⟩⟩
    · have hk' : k = r := by rw [Fintype.card_fin] at hmid; omega
      subst k
      have hEven : Even (n + 1) := by rw [Fintype.card_fin] at hmid; exact ⟨r, by omega⟩
      let neg := decide (c ≠ (-1 : ℂ) ^ r)
      have hc' : c = (-1 : ℂ) ^ r * if neg then -1 else 1 := by
        rcases Nat.even_or_odd r with hr | hr <;> rcases hc with he | he <;>
          simp [neg, he, hr.neg_one_pow] <;> norm_num
      refine ⟨.middle hEven neg, ?_⟩
      change Nonempty (Representation.Equiv ρ
        (evenSignedSubsetEigenspace r hmid ((-1 : ℂ) ^ r * if neg then -1 else 1)).toRepresentation)
      rw [← hc']
      exact ⟨e⟩

/-- The Weyl representation in each row is self-contragredient, including
each separate middle degree sign. -/
def typeDSpinWeylFDRep_selfDual (a : TypeDSpinWeylRows n) :
    Representation.Equiv (typeDSpinWeylFDRep a).ρ
      (Representation.dual (typeDSpinWeylFDRep a).ρ) := by
  cases a with
  | twoRow k =>
    let φ := SemidirectProduct.rightHom.comp (W).subtype
    let τ := (typeATwoRowFDRep n k.val).ρ
    let e := typeATwoRowFDRep_selfDual n k.val
    refine Representation.Equiv.mk e.toLinearEquiv (fun g ↦ ?_)
    change e.toLinearEquiv.toLinearMap.comp (τ (φ g)) =
      (Module.Dual.transpose (τ (φ g⁻¹))).comp e.toLinearEquiv.toLinearMap
    rw [map_inv φ]
    exact e.isIntertwining' (φ g)
  | exterior k hk =>
    let e := signedSubsetRepresentationSelfDual (ι := J) k
    exact Representation.Equiv.mk e.toLinearEquiv (fun g ↦ e.isIntertwining' g.val)
  | middle h neg =>
    let t := (-1 : ℂ) ^ r * if neg then -1 else 1
    have ht : t * t = 1 := by
      cases neg <;> simp [t, ← mul_pow] <;> ring
    exact evenSignedSubsetEigenspaceSelfDual r (typeDSpin_middleDegree h) t ht (MonoidHom.id W)

/-- Each Weyl representation specified by the table is irreducible. -/
theorem typeDSpinWeylFDRep_irreducible (a : TypeDSpinWeylRows n) : IsIrreducible (typeDSpinWeylFDRep a).ρ := by
  cases a with
  | twoRow k =>
    let p := SemidirectProduct.rightHom.comp (W).subtype
    have hp : Function.Surjective p := fun g ↦ ⟨evenSignedUnsigned g, rfl⟩
    change IsIrreducible ((typeATwoRowFDRep n k.val).ρ.comp p)
    apply (irreducible_comp_surjective_iff p hp (typeATwoRowFDRep n k.val).ρ).mpr
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero => exact trivialComplexRepresentation_irreducible
    | succ k => exact twoRowDeletionKernel_irreducible (by rw [Fintype.card_fin]; omega)
  | exterior k hk =>
    exact signedSubsetRepresentation_even_irreducible k (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega)
  | middle h neg =>
    let t := (-1 : ℂ) ^ r * if neg then -1 else 1
    have ht : t * t = 1 := by cases neg <;> simp [t, ← mul_pow] <;> ring
    exact evenSignedSubsetEigenspace_irreducible r (typeDSpin_middleDegree h) t ht

end

section

open CategoryTheory LieAlgebra LieModule RealCoveringGroup Representation RootPairing
open scoped ContDiff Manifold MonoidAlgebra TensorProduct

set_option quotPrecheck false

/-- The factor through which the genuine inducing representation acts. -/
inductive TypeDSpinFactor
  | left
  | right
  deriving DecidableEq

variable {n : ℕ}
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

section CompactObjects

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
variable [ChartedSpace HK K̃[C,θ]] [LieGroup IK ∞ K̃[C,θ]]
  [IK.Boundaryless] [BoundarylessManifold IK K̃[C,θ]] [CompactSpace K̃[C,θ]] [ConnectedSpace K̃[C,θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] [(IsKilling.rootSystem a).IsNotG2]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {γ : a.root → ℝ → K̃[C,θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ γ)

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

end CompactObjects

end

open LieAlgebra Matrix Module RealCoveringGroup Representation
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false
set_option Elab.async false

variable {n : ℕ} {L R K : Type*} [Group L] [Group R] [Group K]

local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J

/-- The ordinary orthogonal factor of a Table 5 row, with the middle
exterior power split using the oriented Hodge operator. -/
def typeDSpinTableFiveOrdinaryFactor (x : TypeDSpinTableFiveEntry n) : FDRep ℂ SO :=
  match x.weylRow with
  | .twoRow _ => FDRep.of (Representation.trivial ℂ SO ℂ)
  | .exterior k _ => FDRep.of (compactExteriorPowerRepresentation (ι := J) k)
  | .middle H _ =>
      let T := compactMiddleExteriorEigenspace («J» := J) r (typeDSpin_middleDegree H)
        (typeDExteriorSpinHodgePhase r * if x.exteriorLastNegative then -1 else 1)
      FDRep.of (V := T.toSubmodule) T.toRepresentation

section Weight

variable [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

/-- The dominant weight relative to consecutively ordered coordinate
planes, with the sign of each coordinate taken using the specified rotation. -/
def HasTypeDSpinFactorWeight
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (τ : Representation ℂ R V) (highestWeight : Fin r → ℤ) : Prop :=
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  ∃ (hs : IsSmoothFiniteRepresentation (I := Iₒ) hV τ)
    (opp : J → J) (ho : Function.Involutive opp) (p : Fin r ↪ J) (h : J → ℝ)
    (d : (ℂ ⊗[ℝ] GroupLieAlgebra Iₒ R) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (f : Fin r → U),
    (∀ i, h (opp i) = -h i) ∧ Function.Injective h ∧ (∀ i, 0 < h (p i)) ∧
    (∀ i, 0 < h i → ∃ j, p j = i) ∧ StrictAnti (h ∘ p) ∧
    (∀ i, f i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false) ∧
      f i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true) ∧
      d (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₒ)
        (typeACoveredCompactPlaneRotation C hp (f i))
        (typeACoveredCompactPlaneRotation_zero C hp (f i))) =
        orthogonalPairingRootVector opp ho (p i) (p i)) ∧
    HasPairedCompactHighestWeight p opp ho h d hV τ hs (fun i ↦ (highestWeight i : ℂ) / 2)

private local instance {H : Type*} [Group H] (X : FDRep ℂ H) : Module ℝ X :=
  Module.restrictScalars ℝ ℂ _
private local instance {H : Type*} [Group H] (X : FDRep ℂ H) : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ _

/-- The inducing and compact representations for a specified genuine
right factor, with their weights and their tensor factors. -/
def TypeDSpinTableFiveRightShape
    (pL : L →* SO) (x : TypeDSpinTableFiveEntry n) (μ : FDRep ℂ (L × R))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (μ₀ : Representation ℂ (L × R) V) : Prop :=
  ∃ (τ : FDRep ℂ R) (τ₀ : Representation ℂ R V),
    HasTypeDSpinFactorWeight C hp inferInstance τ.ρ x.spinDoubledHighestWeight ∧
    HasTypeDSpinFactorWeight C hp hV τ₀
      (typeAGenuinePetiteDoubledWeight r 0 x.inducingChirality.val) ∧
    μ₀ = τ₀.comp (MonoidHom.snd L R) ∧
    Nonempty (Representation.Equiv
      (Representation.tprod
        ((typeDSpinTableFiveOrdinaryFactor x).ρ.comp (pL.comp (MonoidHom.fst L R)))
        (τ.ρ.comp (MonoidHom.snd L R))) μ.ρ)

end Weight

section Product

variable [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
  [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

/-- The factors of a compact type and its inducing extension after
pullback to the product of the two definite spin groups. -/
def TypeDSpinTableFiveShape (e : L × R ≃* K) (x : TypeDSpinTableFiveEntry n)
    (μ : FDRep ℂ K)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (μ₀ : Representation ℂ K V) : Prop :=
  match x.spinFactor with
  | .right => TypeDSpinTableFiveRightShape CR hR CL.proj x
      (FDRep.of (μ.ρ.comp e.toMonoidHom)) hV (μ₀.comp e.toMonoidHom)
  | .left =>
      let c := (MulEquiv.prodComm : R × L ≃* L × R).trans e
      TypeDSpinTableFiveRightShape CL hL CR.proj x
        (FDRep.of (μ.ρ.comp c.toMonoidHom)) hV (μ₀.comp c.toMonoidHom)

end Product

end Langlands.RealCoveringGroups
