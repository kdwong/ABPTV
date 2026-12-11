import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinTableFive
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDExteriorHodgePhase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFour

/-! # Compact factors of the representations in Table 5 -/

noncomputable section

open LieAlgebra Matrix Module RealCoveringGroup Representation
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false
set_option Elab.async false

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {n : ℕ} {L R K : Type*} [Group L] [Group R] [Group K]

local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J

private theorem middleDegree (H : Even (n + 1)) : 2 * r = Fintype.card J := by
  obtain ⟨m, hm⟩ := H
  rw [Fintype.card_fin]
  omega

/-- The ordinary orthogonal factor of a Table 5 row, with the middle
exterior power split using the oriented Hodge operator. -/
def typeDSpinTableFiveOrdinaryFactor (x : TypeDSpinTableFiveEntry n) : FDRep ℂ SO :=
  match x.weylRow with
  | .twoRow _ => FDRep.of (Representation.trivial ℂ SO ℂ)
  | .exterior k _ => FDRep.of (compactExteriorPowerRepresentation (ι := J) k)
  | .middle H _ =>
      let T := compactMiddleExteriorEigenspace («J» := J) r (middleDegree H)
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
