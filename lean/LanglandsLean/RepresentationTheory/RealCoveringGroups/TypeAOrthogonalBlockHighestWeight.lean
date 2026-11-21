import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalConnected

/-! # Highest-weight evaluation of orthogonal block-invariant functionals -/

noncomputable section

open Matrix Module
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator TensorProduct Topology

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "𝔨" => GroupLieAlgebra Iₛ SO
local notation "ιₛ" => ((GeneralLinearGroup.det.comp (K).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := J)))
local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

local instance blockHighestWeightRegularity : LieGroup Iₛ (minSmoothness ℝ 3) SO :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Evaluation of a block-invariant functional at a highest-weight vector
is injective for the compatible paired realization of the compact type.

Blueprint: unitary_shimura.type_a_orthogonal_block_exponential
-/
theorem exists_typeABlockInvariantLinearMap_eq_of_highestVector
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ) hV ρ)
    (A : Finset J) (opp : J → J) (h : J → ℝ)
    (F : LieAlgebra.Orthogonal.so J ℂ ≃ₗ⁅ℂ⁆ L[opp])
    (C : LieSubalgebra ℂ L[opp])
    (hC : ∀ Y : LieAlgebra.Orthogonal.so J ℂ,
      Commute (Y : Matrix J J ℂ) (Matrix.diagonal fun i ↦ if i ∈ A then (1 : ℂ) else -1) ↔
        F Y ∈ C)
    (hs : C.toSubmodule ⊔ (orthogonalPairingBorel opp h).toSubmodule = ⊤) :
    ∃ φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so J ℂ,
      (∀ (z : ℂ) (X : 𝔨) (i j : J), (φ (z ⊗ₜ[ℝ] X) : Matrix J J ℂ) i j =
        z * (((2 : ℝ) • ((show ↥S from X) : M)) i j : ℝ)) ∧
      let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp (φ.trans F).symm.toLieHom
      ∀ v : V, v ≠ 0 →
        (∀ Y ∈ orthogonalPairingBorel opp h, ∃ z : ℂ, d Y v = z • v) →
        ∀ f g : V →ₗ[ℂ] ℂ,
          (∀ k : SO, ιₛ k ∈ typeAOrthogonalBlockSubgroup A → ∀ w : V, f (ρ k w) = f w) →
          (∀ k : SO, ιₛ k ∈ typeAOrthogonalBlockSubgroup A → ∀ w : V, g (ρ k w) = g w) →
            f v = g v → f = g := by
  obtain ⟨φ, hφ, hkill⟩ := exists_typeABlockInvariantLinearMap_annihilates_complex_differential hV ρ hρ A
  refine ⟨φ, hφ, ?_⟩
  intro d v hv hb f g hf hg he
  let : LieRingModule L[opp] V := LieRingModule.compLieHom V d
  let : LieModule ℂ L[opp] V := LieModule.compLieHom V d
  let : PathConnectedSpace SO := pathConnectedSpace_standardSpecialOrthogonal (J := J)
  let : ConnectedSpace SO := PathConnectedSpace.connectedSpace
  let : LieModule.IsIrreducible ℂ L[opp] V :=
    isIrreducible_orthogonal_differential hV ρ hρ (φ.trans F)
  have hzero (l : V →ₗ[ℂ] ℂ)
      (hl : ∀ k : SO, ιₛ k ∈ typeAOrthogonalBlockSubgroup A → ∀ w : V, l (ρ k w) = l w)
      (X : L[opp]) (hX : X ∈ C) (w : V) : l ⁅X, w⁆ = 0 := by
    have hx : F (F.symm X) ∈ C := (F.apply_symm_apply X).symm ▸ hX
    change l (complexifiedFiniteRepresentationDifferential hV ρ hρ (φ.symm (F.symm X)) w) = 0
    exact hkill l hl (F.symm X) ((hC _).mpr hx) w
  exact annihilatingLinearMap_eq_of_complementary_eigenvector C (orthogonalPairingBorel opp h)
    hs v hv hb f g (hzero f hf) (hzero g hg) he

end Langlands.RealCoveringGroups
