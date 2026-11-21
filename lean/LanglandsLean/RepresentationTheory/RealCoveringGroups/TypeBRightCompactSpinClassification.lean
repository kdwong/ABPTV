import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightSpinCliffordExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCoveredPlaneGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightInducingClassification

/-! Classification of genuine half-level right compact representations through their actual Cartan. -/

noncomputable section

open Matrix CliffordAlgebra RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false

variable {n : ℕ} {L V : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Cl" => CliffordAlgebra Q
local notation "Cl₀" => CliffordAlgebra.even Q

variable
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (E : L ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hz : (E C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hx : ∀ l, (C.proj l).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E l) : Module.End ℝ (Fin (n + 1) → ℝ)))

local notation "Γ" => C.preimage D

variable [ConnectedSpace L]

private theorem rightCompactRealNegativeOne_complex : ((-1 : ℝ) : ℂ) = (-1 : ℂ) := by
  norm_num

local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J

private theorem rightCompactComplexCoordinate_ortho (i j : J) (hij : i ≠ j) :
    Q꜀.IsOrtho (b꜀ i) (b꜀ j) := by
  simpa only [rightCompactRealNegativeOne_complex] using negativeComplexCoordinate_ortho i j hij

include hz hx in
/-- Every genuine irreducible half-level compact action factors on its own carrier
through the actual complex even Clifford algebra. -/
theorem exists_typeBRightCompact_complexCliffordAction
    (ρ : Representation ℂ L V) [IsIrreducible ρ] (hg : C.IsGenuine ρ) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance ρ),
      HasRepresentationLevelAtMost (I := Iₒ) inferInstance ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iₒ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) →
      ∃ T : CliffordAlgebra.even Q꜀ →ₐ[ℂ] Module.End ℂ V,
        ∀ g, T (typeBRightComplexCliffordHom E.toMulEquiv g) = ρ g := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hρ hlevel
  let δ : Representation ℂ Γ V := ρ.comp (Γ).subtype
  have hi : IsIrreducible δ :=
    isIrreducible_typeBCartan_of_half_level C hp inferInstance ρ hρ hlevel
  have hgδ : (preimageCover C D).IsGenuine δ := by
    intro v
    exact hg v
  obtain ⟨R, μ, hμ, hres, _, _, hs, hμlevel⟩ :=
    exists_typeB_right_inducing_spin_extension C hp E hz hx δ hi hgδ
  have heq : ρ = μ := eq_typeBCompact_of_half_level_cartan C hp inferInstance
    ρ μ hρ hs hlevel hμlevel hres.symm
  obtain ⟨T, hT, _⟩ := existsUnique_complexEvenCliffordAction_of_coordinateAction (X := V) w
    (typeDCliffordCoordinate_ortho (-1)) rightCompactComplexCoordinate_ortho R
  refine ⟨T, fun g ↦ ?_⟩
  change T (complexifyCoordinateEvenClifford w
    ⟨E g, spinGroup.mem_even (E g).property⟩) = ρ g
  rw [hT]
  have hact : R ⟨E g, spinGroup.mem_even (E g).property⟩ = μ g := by
    rw [hμ]
    rfl
  exact hact.trans (DFunLike.congr_fun heq g).symm

include hz hx in
/-- In odd right dimension every genuine irreducible half-level compact
representation is equivalent to the explicit spin module. -/
theorem typeBRightCompact_genuine_half_level_equiv_spin
    (ho : Odd (Fintype.card J)) (ρ : Representation ℂ L V)
    [IsIrreducible ρ] (hg : C.IsGenuine ρ) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance ρ),
      HasRepresentationLevelAtMost (I := Iₒ) inferInstance ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iₒ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) →
      Nonempty (Representation.Equiv ρ
        ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
          (typeBRightComplexCliffordHom E.toMulEquiv))) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hρ hlevel
  let δ : Representation ℂ Γ V := ρ.comp (Γ).subtype
  letI : IsIrreducible δ :=
    isIrreducible_typeBCartan_of_half_level C hp inferInstance ρ hρ hlevel
  have hgδ : (preimageCover C D).IsGenuine δ := by intro v; exact hg v
  obtain ⟨T, hfull⟩ := exists_typeBRightCompact_complexCliffordAction C hp E hz hx
    ρ hg hρ hlevel
  obtain ⟨T', hres, hE⟩ := typeBRightCartan_equiv_spin_of_evenCliffordEquiv C
    E.toMulEquiv hz hx rightCompactComplexCoordinate_ortho
    (typeBRightOddCliffordExteriorEquiv («J» := J) ho) δ hgδ
  have hlin : T.toLinearMap = T'.toLinearMap :=
    LinearMap.ext_on_range
      (span_typeBRightCartan_complexClifford_eq_top C E.toMulEquiv hx
        rightCompactComplexCoordinate_ortho)
      (fun g ↦ (hfull g.val).trans (DFunLike.congr_fun hres g).symm)
  have hρT : ρ = T'.toMonoidHom.comp (typeBRightComplexCliffordHom E.toMulEquiv) := by
    apply DFunLike.ext
    intro g
    exact (hfull g).symm.trans (DFunLike.congr_fun hlin _)
  rw [hρT]
  exact hE

include hz hx in
/-- In positive even right dimension every genuine irreducible half-level compact
representation is equivalent to one of the two explicit half-spin modules. -/
theorem typeBRightCompact_genuine_half_level_equiv_halfSpin
    (he : Even (Fintype.card J)) (ρ : Representation ℂ L V)
    [IsIrreducible ρ] (hg : C.IsGenuine ρ) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance ρ),
      HasRepresentationLevelAtMost (I := Iₒ) inferInstance ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iₒ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) →
      ∃ ε : ℂ, ε * ε = 1 ∧ Nonempty (Representation.Equiv ρ
        ((evenCliffordVolumeAction Q꜀ b꜀ rightCompactComplexCoordinate_ortho
          (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
          (typeBRightComplexCliffordHom E.toMulEquiv))) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hρ hlevel
  let δ : Representation ℂ Γ V := ρ.comp (Γ).subtype
  letI : IsIrreducible δ :=
    isIrreducible_typeBCartan_of_half_level C hp inferInstance ρ hρ hlevel
  have hgδ : (preimageCover C D).IsGenuine δ := by intro v; exact hg v
  obtain ⟨T, hfull⟩ := exists_typeBRightCompact_complexCliffordAction C hp E hz hx
    ρ hg hρ hlevel
  have hnorm (i : J) : Q꜀ (b꜀ i) = -1 := by
    simpa only [rightCompactRealNegativeOne_complex] using negativeComplexCoordinate_sq i
  obtain ⟨T', hres, ε, hε, hE⟩ := typeBRightCartan_equiv_halfSpin_of_cliffordEquiv C
    E.toMulEquiv hz hx rightCompactComplexCoordinate_ortho he
    (typeBRightEvenCliffordExteriorEquiv («J» := J) he)
    (normalizedCoordinateCliffordVolume_sq Q꜀ b꜀ rightCompactComplexCoordinate_ortho hnorm) δ hgδ
  have hlin : T.toLinearMap = T'.toLinearMap :=
    LinearMap.ext_on_range
      (span_typeBRightCartan_complexClifford_eq_top C E.toMulEquiv hx
        rightCompactComplexCoordinate_ortho)
      (fun g ↦ (hfull g.val).trans (DFunLike.congr_fun hres g).symm)
  have hρT : ρ = T'.toMonoidHom.comp (typeBRightComplexCliffordHom E.toMulEquiv) := by
    apply DFunLike.ext
    intro g
    exact (hfull g).symm.trans (DFunLike.congr_fun hlin _)
  refine ⟨ε, hε, ?_⟩
  rw [hρT]
  exact hE

end Langlands.RealCoveringGroups
