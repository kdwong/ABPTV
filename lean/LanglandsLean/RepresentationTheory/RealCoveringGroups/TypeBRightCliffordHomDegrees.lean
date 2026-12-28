import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordNormalizerHom
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordDegreeSumRepresentation
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.MultiplicityTensorDirectSum

/-! The complementary-degree decomposition of the right spin Hom. -/

noncomputable section

open CliffordAlgebra Module Representation

namespace Langlands.RealCoveringGroups

attribute [local instance] tensorAddCommGroup
attribute [local instance] directSumTensorAddCommGroup

set_option quotPrecheck false

variable {G I X V : Type*} [Group G] [Fintype I] [LinearOrder I]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  (w : I → ℝ)

local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Q" => QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))
local notation "b" => Pi.basisFun ℂ I
local notation "ω" => normalizedCoordinateCliffordVolume Q b
local notation "D" => Fin (Fintype.card I / 2 + 1)

variable (s : G →* spinGroup (QuadraticMap.weightedSumSquares ℝ w))

local notation "u" => (realSpinComplexUnits w).comp s
local notation "u₀" => (realSpinComplexEvenUnits w).comp s
local notation "R" => algebraUnitConjugation u
local notation "f" => fun g ↦ complexCoordinateSpinIsometry w (s g)
local notation "act" => fun g x ↦ algebraUnitConjugation_realSpin_eq_cliffordMap w (s g) x
local notation "P[" h "," m "]" => cliffordExteriorPairSubrepresentation Q b R f act h m
local notation "C" => cliffordEvenSubrepresentation Q R f act

/-- The restriction of full Clifford conjugation to the even algebra
is the conjugation action of the complex even Clifford units. -/
def rightSpinEvenConjugationEquiv :
    (algebraUnitConjugation u₀).Equiv (C).toRepresentation := by
  refine Representation.Equiv.mk (LinearEquiv.refl ℂ _) ?_
  intro g
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

local notation "repspin[" F "]" =>
  (F : CliffordAlgebra.even Q ≃ₐ[ℂ] Module.End ℂ V).toAlgHom.toMonoidHom.comp
    ((Units.coeHom (CliffordAlgebra.even Q)).comp u₀)

set_option backward.isDefEq.respectTransparency false in
/-- In odd dimension the Hom of the spin representation with itself
is the direct sum of the even parts of the complementary pairs. -/
def rightSpinHomDirectSumEquiv
    (F : CliffordAlgebra.even Q ≃ₐ[ℂ] Module.End ℂ V)
    (horth : ∀ i j, i ≠ j → (Q).IsOrtho (b i) (b j)) :
    Representation.Equiv (linHom repspin[F] repspin[F])
      (Representation.directSum (fun m : D ↦ (P[horth,m] ⊓ C).toRepresentation)) :=
  (algebraUnitConjugationEquivHom F u₀).symm.trans
    ((rightSpinEvenConjugationEquiv w s).trans
      (evenCliffordExteriorPairDirectSumRepresentationEquiv Q b R f act horth).symm)

variable (horth : ∀ i j, i ≠ j →
  (QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))).IsOrtho
    (Pi.basisFun ℂ I i) (Pi.basisFun ℂ I j))

local notation "hfix" => fun g ↦ complexCoordinateSpinIsometry_volume w horth (s g)
local notation "comm" => fun g ↦ normalizedCoordinateCliffordVolume_commute_even Q b horth
  (complexCoordinateSpinUnit w (s g) : CliffordAlgebra Q) (complexCoordinateSpinUnit_mem_even w (s g))
local notation "T[" ε "," γ "]" => cliffordVolumeHomSubrepresentation Q b R f act hfix ε γ
local notation "S[" F "," ε "]" => (algebraVolumeEigenspace F u ω comm ε).toRepresentation

/-- In even dimension the Hom between the two indicated half-spin
representations is the direct sum of the corresponding joint volume
eigenspaces in the complementary pairs. -/
def rightHalfSpinHomDirectSumEquiv
    (F : CliffordAlgebra Q ≃ₐ[ℂ] Module.End ℂ V)
    (hnorm : ∀ i, Q (b i) = -1) (heven : Even (Fintype.card I))
    (ε γ : ℂ) (hε : ε * ε = 1) :
    Representation.Equiv (linHom S[F,ε] S[F,γ])
      (Representation.directSum (fun m : D ↦ (P[horth,m] ⊓ T[ε,γ]).toRepresentation)) := by
  have hω := normalizedCoordinateCliffordVolume_sq Q b horth hnorm
  have ht : volumeHomConjugation u ω comm ε γ = T[ε,γ] := by
    apply Subrepresentation.toSubmodule_injective
    rfl
  refine (volumeHomConjugationEquivHom F u ω hω comm ε γ hε).symm.trans ?_
  rw [ht]
  exact (evenRankVolumeHomDirectSumRepresentationEquiv Q b R f act horth hnorm
    heven hfix ε γ).symm

/-- The full multiplicity for a compact exterior factor and a right
half-spin factor decomposes into the invariants of the associated
joint volume summands. -/
def rightHalfSpinMultiplicityDirectSumEquiv [FiniteDimensional ℂ X]
    (H : Subgroup G) [H.Normal] (α : Representation ℂ G X)
    (F : CliffordAlgebra Q ≃ₐ[ℂ] Module.End ℂ V)
    (hnorm : ∀ i, Q (b i) = -1) (heven : Even (Fintype.card I))
    (ε γ : ℂ) (hε : ε * ε = 1) :
    (normalizerMultiplicityRepresentation H (α.tprod S[F,ε]) S[F,γ]).Equiv
      (Representation.directSum (fun m : D ↦
        (α.dual.tprod ((P[horth,m] ⊓ T[ε,γ]).toRepresentation)).quotientToInvariants H)) :=
  (normalizerMultiplicityDecomposeRightHom H α S[F,ε] S[F,γ]
    (fun m : D ↦ (P[horth,m] ⊓ T[ε,γ]).toRepresentation)
    (rightHalfSpinHomDirectSumEquiv w s horth F hnorm heven ε γ hε))

/-- The corresponding full multiplicity in odd dimension is a sum
over the even parts of the complementary Clifford degrees. -/
def rightSpinMultiplicityDirectSumEquiv [FiniteDimensional ℂ X]
    (H : Subgroup G) [H.Normal] (α : Representation ℂ G X)
    (F : CliffordAlgebra.even Q ≃ₐ[ℂ] Module.End ℂ V) :
    (normalizerMultiplicityRepresentation H (α.tprod repspin[F]) repspin[F]).Equiv
      (Representation.directSum (fun m : D ↦
        (α.dual.tprod ((P[horth,m] ⊓ C).toRepresentation)).quotientToInvariants H)) :=
  (normalizerMultiplicityDecomposeRightHom H α repspin[F] repspin[F]
    (fun m : D ↦ (P[horth,m] ⊓ C).toRepresentation)
    (rightSpinHomDirectSumEquiv w s F horth))

end Langlands.RealCoveringGroups
