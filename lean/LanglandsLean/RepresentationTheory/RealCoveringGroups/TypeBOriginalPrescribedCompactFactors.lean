import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalLeftFactorRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightInducingClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordCompactRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinExteriorLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactExtension

/-!
# The compact exterior and spin factors of Table 6

The spectral bounds are those of the actual rotations lifted to the
two compact covers. The exterior and Hodge factors have bound one,
and the irreducible spin and half-spin factors have bound one half.
-/

noncomputable section

open CliffordAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

section PositiveFactor

variable {n : ℕ} {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local notation "J" => Fin (n + 2)
local notation "P" => Unit ⊕ₗ Fin (n + 1)
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "U" => ((Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ₗ Fin (n + 1)) ℝ) L)
  (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup (Unit ⊕ₗ Fin (n + 1)) ℝ))

local notation "CL₀" => typeBPositiveCoordinateCover CL
local notation "hpL₀" => typeBPositiveCoordinateCover_isCoveringMap CL hpL
local notation "Zₗ" => fun v : U ↦ rootCompactGenerator (I := Iₒ)
  (typeACoveredCompactPlaneRotation CL₀ hpL₀ v) (typeACoveredCompactPlaneRotation_zero CL₀ hpL₀ v)
local notation "exterior[" k "]" => (compactExteriorPowerRepresentation (ι := P) (k)).comp CL.proj

include hpL in
/-- The trivial left factor of the single-factor row has level zero. -/
theorem exists_levelZero_typeBOriginalTrivialFactor :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace CL₀ hpL₀
    letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
    let ρ := Representation.trivial ℂ L ℂ
    ∃ h : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance ρ,
      Representation.IsIrreducible ρ ∧ HasRepresentationLevelAtMost _ ρ h Zₗ 0 := by
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace CL₀ hpL₀
  letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
  exact ⟨trivialComplexRepresentation_smooth, trivialComplexRepresentation_irreducible,
    trivialComplexRepresentation_level_zero Zₗ⟩

include hpL in
set_option backward.isDefEq.respectTransparency false in
/-- The original positive-cover exterior power is smooth with unit
level bound on all lifted coordinate rotations. -/
theorem exists_levelOne_typeBOriginalExteriorFactor (k : ℕ) :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace CL₀ hpL₀
    letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
    ∃ h : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance exterior[k],
      HasRepresentationLevelAtMost _ exterior[k] h Zₗ 1 := by
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace CL₀ hpL₀
  letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
  let u : P ≃ J := typeBPositiveCoordinateEquiv n
  let ρ := compactExteriorPowerRepresentation (ι := J) k
  let σ := ρ.comp (CL₀).proj
  have hd : IsLocalDiffeomorph Iₒ Iₒ ∞ ((CL₀).proj : L → Matrix.specialOrthogonalGroup J ℝ) :=
    localHomeomorphPullback_isLocalDiffeomorph (hpL₀).isLocalHomeomorph
  obtain ⟨hρ, hBound⟩ := exists_smooth_levelOne_compactExteriorPower (n := n + 1) k
  let hσ := hρ.comp (CL₀).proj hd.contMDiff
  have hσlevel := hasRepresentationLevelAtMost_comp_of_restricted_rotations
    (I := Iₒ) (I' := Iₒ) (ι := U) (ι' := U)
    _ ρ hρ (CL₀).proj hd.contMDiff id (fun v t ↦ typeACompactPlaneRotation v t)
    (fun v t ↦ typeACoveredCompactPlaneRotation CL₀ hpL₀ v t)
    contMDiff_typeACompactPlaneRotation_cayley
    (contMDiff_typeACoveredCompactPlaneRotation CL₀ hpL₀) typeACompactPlaneRotation_zero
    (typeACoveredCompactPlaneRotation_zero CL₀ hpL₀)
    (fun v t ↦ typeACoveredCompactPlaneRotation_proj CL₀ hpL₀ v t) 1 hBound
  let t := compactExteriorPower_coordinateReindexEquiv u k
  let e : Representation.Equiv (exterior[k]) σ :=
    Representation.Equiv.mk t.toLinearEquiv (fun g ↦ t.isIntertwining' (CL.proj g))
  let h := isSmoothFiniteRepresentation_of_representationEquiv hσ e.symm
  exact ⟨h, (hasRepresentationLevelAtMost_iff_of_equiv _ _ exterior[k] σ h hσ e Zₗ 1).mpr hσlevel⟩

/-- Below the middle the positive-cover exterior factor is irreducible. -/
theorem irreducible_typeBOriginalExteriorFactor (k : ℕ) (hk : 2 * k < Fintype.card P) :
    Representation.IsIrreducible exterior[k] :=
  (irreducible_comp_surjective_iff CL.proj CL.surjective _).mpr
    (irreducible_orthogonalExteriorPower_below_middle k hk)

private local instance typeBOriginalMiddleExteriorAddCommGroup
    (k : ℕ) (hk : 2 * k = Fintype.card P) (a : ℂ) :
    AddCommGroup ↥((compactMiddleExteriorEigenspace («J» := P) k hk a).toSubmodule) :=
  Submodule.addCommGroup _

include hpL in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3300000 in
/-- Either middle Hodge factor is smooth and irreducible. The spectral
bound is inherited from the full exterior power. -/
theorem exists_levelOne_typeBOriginalMiddleExteriorFactor
    (k : ℕ) (hk : 2 * k = Fintype.card P) (a : ℂ) (ha : a * a = (-1 : ℂ) ^ k) :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace CL₀ hpL₀
    letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
    let H := compactMiddleExteriorEigenspace («J» := P) k hk a
    let ρ : Representation ℂ L ↥H.toSubmodule := H.toRepresentation.comp CL.proj
    ∃ h : IsSmoothFiniteRepresentation (I := Iₒ)
      (inferInstance : Module.Finite ℂ ↥H.toSubmodule) ρ,
      Representation.IsIrreducible ρ ∧ HasRepresentationLevelAtMost _ ρ h Zₗ 1 := by
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace CL₀ hpL₀
  letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
  intro H ρ
  obtain ⟨hσ, hBound⟩ := exists_levelOne_typeBOriginalExteriorFactor CL hpL k
  let j : IntertwiningMap ρ (exterior[k]) := ⟨H.toSubmodule.subtype, fun _ ↦ rfl⟩
  have hj : Function.Injective j := Subtype.val_injective
  let hρ := isSmoothFiniteRepresentation_of_injective_intertwining
    inferInstance (inferInstance : Module.Finite ℂ ↥H.toSubmodule)
    exterior[k] ρ hσ j.toLinearMap hj (j.isIntertwining _ _)
  refine ⟨hρ, ?_, hBound.of_injective_intertwining j hj⟩
  exact (irreducible_comp_surjective_iff CL.proj CL.surjective _).mpr
    (irreducible_orthogonalMiddleExterior_eigenspace k hk a ha)

end PositiveFactor

section NegativeFactor

set_option autoImplicit false

variable {n : ℕ} {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]

local notation "J" => Fin (n + 1)
local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Qℝ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Qℂ" => QuadraticMap.weightedSumSquares ℂ (fun j : J ↦ (w j : ℂ))
local notation "b" => Pi.basisFun ℂ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "U" => ((Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J)
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
local notation "spinCoordinates" => Fin (Fintype.card J / 2)

private local instance : FiniteDimensional ℂ (ExteriorAlgebra ℂ (spinCoordinates → ℂ)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ spinCoordinates).ExteriorAlgebra

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

local notation "Zᵣ" => fun v : U ↦ rootCompactGenerator (I := Iₒ)
  (typeACoveredCompactPlaneRotation CR hpR v) (typeACoveredCompactPlaneRotation_zero CR hpR v)

private theorem originalSpin_coordinate_ortho (i j : J) (hij : i ≠ j) :
    (Qℂ).IsOrtho (b i) (b j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

private theorem originalSpin_coordinate_sq (i : J) : Qℂ (b i) = -1 := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_sq i

private local instance : Algebra ℝ (CliffordAlgebra.even Qℂ) := Algebra.compHom _ Complex.ofRealHom
private local instance : IsScalarTower ℝ ℂ (CliffordAlgebra.even Qℂ) :=
  IsScalarTower.of_algebraMap_eq' rfl
private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom
private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ (Module.End ℂ V) := IsScalarTower.of_algebraMap_eq' rfl

include hpR in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A surjective even Clifford action gives the prescribed irreducible
compact spin action with level at most one half. -/
theorem exists_levelHalf_typeBOriginalSpinOfClifford
    (ER : R ≃ₜ* spinGroup Qℝ)
    (hzER : (ER CR.z : CliffordAlgebra Qℝ) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qℝ (ER r) : Module.End ℝ (J → ℝ)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (T : CliffordAlgebra.even Qℂ →ₐ[ℂ] Module.End ℂ V) (hT : Function.Surjective T) :
    letI : ChartedSpace ↥S R := typeACoveredCompactChartedSpace CR hpR
    letI : LieGroup Iₒ ∞ R := typeACoveredCompactLieGroup CR hpR
    let σ := T.toMonoidHom.comp (typeBRightComplexCliffordHom ER.toMulEquiv)
    ∃ hσ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance σ,
      Representation.IsIrreducible σ ∧ CR.IsGenuine σ ∧ HasRepresentationLevelAtMost _ σ hσ Zᵣ (1 / 2) := by
  letI : ChartedSpace ↥S R := typeACoveredCompactChartedSpace CR hpR
  letI : LieGroup Iₒ ∞ R := typeACoveredCompactLieGroup CR hpR
  intro σ
  let TR := (T.restrictScalars ℝ).comp (complexifyCoordinateEvenClifford w)
  have hσ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance σ :=
    isSmoothFiniteRepresentation_evenCliffordCompact (-1) CR hpR ER TR
  have hLevel : HasRepresentationLevelAtMost _ σ hσ Zᵣ (1 / 2) :=
    hasRepresentationLevelAtMost_evenCliffordCompact (-1) CR hpR ER TR (Or.inr rfl) hxER hσ
  obtain ⟨hi, hg⟩ := typeBRightCartan_irreducible_genuine_of_clifford CR ER.toMulEquiv
    hxER originalSpin_coordinate_ortho hzER T hT
  letI : Representation.IsIrreducible (σ.comp (CR.preimage D).subtype) := hi
  exact ⟨hσ, isIrreducible_of_restriction σ (CR.preimage D).subtype, fun v ↦ hg v, hLevel⟩

include hpR in
/-- The canonical odd-dimensional spin factor is smooth, genuine and
irreducible, with all coordinate-plane levels at most one half. -/
theorem exists_levelHalf_typeBOriginalOddSpinFactor
    (ER : R ≃ₜ* spinGroup Qℝ)
    (hzER : (ER CR.z : CliffordAlgebra Qℝ) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qℝ (ER r) : Module.End ℝ (J → ℝ)))
    (ho : Odd (Fintype.card J)) :
    letI : ChartedSpace ↥S R := typeACoveredCompactChartedSpace CR hpR
    letI : LieGroup Iₒ ∞ R := typeACoveredCompactLieGroup CR hpR
    let T := (typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom
    let σ := T.toMonoidHom.comp (typeBRightComplexCliffordHom ER.toMulEquiv)
    ∃ hσ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance σ,
      Representation.IsIrreducible σ ∧ CR.IsGenuine σ ∧ HasRepresentationLevelAtMost _ σ hσ Zᵣ (1 / 2) :=
  exists_levelHalf_typeBOriginalSpinOfClifford CR hpR ER hzER hxER _
    (typeBRightOddCliffordExteriorEquiv («J» := J) ho).surjective

include hpR in
set_option backward.isDefEq.respectTransparency false in
/-- Each prescribed normalized volume sign yields a genuine irreducible
half-spin factor of level at most one half. -/
theorem exists_levelHalf_typeBOriginalEvenHalfSpinFactor
    (ER : R ≃ₜ* spinGroup Qℝ)
    (hzER : (ER CR.z : CliffordAlgebra Qℝ) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qℝ (ER r) : Module.End ℝ (J → ℝ)))
    (he : Even (Fintype.card J)) (ε : ℂ) (hε : ε * ε = 1) :
    letI : ChartedSpace ↥S R := typeACoveredCompactChartedSpace CR hpR
    letI : LieGroup Iₒ ∞ R := typeACoveredCompactLieGroup CR hpR
    let F := typeBRightEvenCliffordExteriorEquiv («J» := J) he
    let T := evenCliffordVolumeAction Qℂ b originalSpin_coordinate_ortho F ε
    let σ := T.toMonoidHom.comp (typeBRightComplexCliffordHom ER.toMulEquiv)
    ∃ hσ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance σ,
      Representation.IsIrreducible σ ∧ CR.IsGenuine σ ∧ HasRepresentationLevelAtMost _ σ hσ Zᵣ (1 / 2) := by
  letI : ChartedSpace ↥S R := typeACoveredCompactChartedSpace CR hpR
  letI : LieGroup Iₒ ∞ R := typeACoveredCompactLieGroup CR hpR
  intro F T σ
  have hΩ := normalizedCoordinateCliffordVolume_sq Qℂ b originalSpin_coordinate_ortho
    originalSpin_coordinate_sq
  letI := nontrivial_evenCliffordVolumeEigenspace Qℂ b originalSpin_coordinate_ortho F he hΩ ε hε
  exact exists_levelHalf_typeBOriginalSpinOfClifford CR hpR ER hzER hxER T
    (evenCliffordVolumeAction_surjective Qℂ b originalSpin_coordinate_ortho F he hΩ ε hε)

end NegativeFactor


end Langlands.RealCoveringGroups
