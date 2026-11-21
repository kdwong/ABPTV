import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactSpinClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityMap

/-! Original compact spin targets and their full quotient multiplicity actions. -/

noncomputable section

open Matrix CliffordAlgebra RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false

section TargetTransport

variable {L R K N V W U Y : Type*} [Group L] [Group R] [Group K] [Group N]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]

set_option backward.isDefEq.respectTransparency false in
/-- A right-factor comparison on the covering product gives an equivalence
of representations of the original compact group on the actual carriers. -/
def compactRightTargetEquiv
    (e : L × R ≃* K) (τ : Representation ℂ K V)
    (σ : Representation ℂ R W) (η : Representation ℂ R Y)
    (F : Representation.Equiv (τ.comp e.toMonoidHom) (σ.comp (MonoidHom.snd L R)))
    (T : Representation.Equiv σ η) :
    Representation.Equiv τ
      (η.comp ((MonoidHom.snd L R).comp e.symm.toMonoidHom)) := by
  let S : Representation.Equiv (σ.comp (MonoidHom.snd L R))
      (η.comp (MonoidHom.snd L R)) :=
    Representation.Equiv.mk T.toLinearEquiv (fun p ↦ T.toIntertwiningMap.isIntertwining' p.2)
  let F' := F.trans S
  refine Representation.Equiv.mk F'.toLinearEquiv (fun k ↦ ?_)
  apply LinearMap.ext
  intro v
  have h := F'.toIntertwiningMap.isIntertwining _ _ (e.symm k) v
  change F' (τ (e (e.symm k)) v) = η (e.symm k).2 (F' v) at h
  rw [e.apply_symm_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The original right-target comparison identifies the full quotient
multiplicity representations after restriction to the given normalizer. -/
def compactRightTargetNormalizerMultiplicityEquiv
    (D : Subgroup N) [D.Normal] (i : N →* K) (μ : Representation ℂ N U)
    (e : L × R ≃* K) (τ : Representation ℂ K V)
    (σ : Representation ℂ R W) (η : Representation ℂ R Y)
    (F : Representation.Equiv (τ.comp e.toMonoidHom) (σ.comp (MonoidHom.snd L R)))
    (T : Representation.Equiv σ η) :
    Representation.Equiv
      (normalizerMultiplicityRepresentation D μ (τ.comp i))
      (normalizerMultiplicityRepresentation D μ
        ((η.comp ((MonoidHom.snd L R).comp e.symm.toMonoidHom)).comp i)) := by
  let S := compactRightTargetEquiv e τ σ η F T
  let S' : Representation.Equiv (τ.comp i)
      ((η.comp ((MonoidHom.snd L R).comp e.symm.toMonoidHom)).comp i) :=
    Representation.Equiv.mk S.toLinearEquiv (fun n ↦ S.toIntertwiningMap.isIntertwining' (i n))
  exact normalizerMultiplicityEquiv D μ S'

end TargetTransport

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {L R K V W : Type*}
  [Group L] [Group K]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [ConnectedSpace R]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  [FiniteDimensional ℂ W]

local notation "J" => Fin (n + 1)
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J

variable
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

private theorem originalRightCoordinateOrtho (i j : J) (hij : i ≠ j) :
    Q꜀.IsOrtho (b꜀ i) (b꜀ j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

variable
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (E : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hz : (E C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E r) : Module.End ℝ (Fin (n + 1) → ℝ)))

include hz hx

set_option backward.isDefEq.respectTransparency false in
/-- In odd right dimension the original compact representation with a genuine
half-level right factor is equivalent to the explicit spin target. -/
theorem typeBOriginalCompact_right_half_level_equiv_spin
    (ho : Odd (Fintype.card J)) (e : L × R ≃* K)
    (τ : Representation ℂ K V) (σ : Representation ℂ R W) [IsIrreducible σ]
    (hg : C.IsGenuine σ)
    (F : Representation.Equiv (τ.comp e.toMonoidHom) (σ.comp (MonoidHom.snd L R))) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ),
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun fR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation C hp fR)
          (typeACoveredCompactPlaneRotation_zero C hp fR)) (1 / 2) →
      Nonempty (Representation.Equiv τ
        (((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
          (typeBRightComplexCliffordHom E.toMulEquiv)).comp
            ((MonoidHom.snd L R).comp e.symm.toMonoidHom))) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hσ hhalf
  obtain ⟨T⟩ := typeBRightCompact_genuine_half_level_equiv_spin C hp E hz hx ho σ hg hσ hhalf
  exact ⟨compactRightTargetEquiv e τ σ _ F T⟩

set_option backward.isDefEq.respectTransparency false in
/-- In even right dimension the original compact representation with a genuine
half-level right factor is equivalent to one of the explicit half-spin targets. -/
theorem typeBOriginalCompact_right_half_level_equiv_halfSpin
    (he : Even (Fintype.card J)) (e : L × R ≃* K)
    (τ : Representation ℂ K V) (σ : Representation ℂ R W) [IsIrreducible σ]
    (hg : C.IsGenuine σ)
    (F : Representation.Equiv (τ.comp e.toMonoidHom) (σ.comp (MonoidHom.snd L R))) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ),
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun fR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation C hp fR)
          (typeACoveredCompactPlaneRotation_zero C hp fR)) (1 / 2) →
      ∃ ε : ℂ, ε * ε = 1 ∧ Nonempty (Representation.Equiv τ
        (((evenCliffordVolumeAction Q꜀ b꜀ originalRightCoordinateOrtho
          (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
            (typeBRightComplexCliffordHom E.toMulEquiv)).comp
              ((MonoidHom.snd L R).comp e.symm.toMonoidHom))) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hσ hhalf
  obtain ⟨ε, hε, ⟨T⟩⟩ :=
    typeBRightCompact_genuine_half_level_equiv_halfSpin C hp E hz hx he σ hg hσ hhalf
  exact ⟨ε, hε, ⟨compactRightTargetEquiv e τ σ _ F T⟩⟩

end Langlands.RealCoveringGroups
