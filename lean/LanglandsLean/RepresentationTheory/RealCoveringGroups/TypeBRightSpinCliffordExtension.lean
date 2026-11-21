import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordCompactRepresentation

/-! The right inducing types in the compact product of type B. -/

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
include hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Every genuine irreducible right Cartan type is the restriction of
a genuine irreducible compact even Clifford action. Its level is at
most one half on every coordinate plane. -/
theorem exists_typeB_right_inducing_spin_extension
    (δ : Representation ℂ Γ V) (hi : Representation.IsIrreducible δ)
    (hg : (preimageCover C D).IsGenuine δ) :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
    letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
    ∃ (F : Cl₀ →ₐ[ℝ] Module.End ℂ V) (μ : Representation ℂ L V),
      μ = evenCliffordCompactRepresentation (-1) E F ∧
      μ.comp (Γ).subtype = δ ∧ C.IsGenuine μ ∧ Representation.IsIrreducible μ ∧
      ∃ hs : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ,
        HasRepresentationLevelAtMost (I := Iₒ) inferInstance μ hs
          (fun e : U ↦ rootCompactGenerator (I := Iₒ)
            (typeACoveredCompactPlaneRotation C hp e)
            (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) := by
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
  letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
  have hsign : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hex :=
    (existsUnique_spinCartanCliffordAction (-1) C E.toMulEquiv hz hx hsign δ hg).exists
  let F : Cl₀ →ₐ[ℝ] Module.End ℂ V := Classical.choose hex
  have hF := Classical.choose_spec hex
  let μ : Representation ℂ L V := evenCliffordCompactRepresentation (-1) E F
  have hμ : μ.comp (Γ).subtype = δ := by
    apply DFunLike.ext
    intro g
    exact hF g
  have hgen : C.IsGenuine μ := by
    intro v
    have h := DFunLike.congr_fun hμ (preimageCover C D).z
    exact (LinearMap.congr_fun h v).trans (hg v)
  letI : Representation.IsIrreducible (μ.comp (Γ).subtype) := hμ.symm ▸ hi
  let hs : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ :=
    isSmoothFiniteRepresentation_evenCliffordCompact (-1) C hp E F
  refine ⟨F, μ, rfl, hμ, hgen, isIrreducible_of_restriction μ (Γ).subtype, ?_⟩
  exact ⟨hs, hasRepresentationLevelAtMost_evenCliffordCompact (-1) C hp E F hsign hx hs⟩

end Langlands.RealCoveringGroups
