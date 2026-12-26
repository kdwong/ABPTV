import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPairedCompactExhaustion

/-! # Spherical multiplicities for a family of paired type A rotations

The home node is `unitary_shimura.type_a_spherical_petite_realization`.
-/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J κ β E H V : Type*} [Fintype J] [DecidableEq J] [LinearOrder J] [Nonempty J]
  [Fintype κ] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace ↥(specialLinearOrthogonalSubgroup J)]
  [ChartedSpace H ↥(specialLinearOrthogonalSubgroup J)]
  [LieGroup I ∞ ↥(specialLinearOrthogonalSubgroup J)]
  [IsTopologicalGroup ↥(specialLinearOrthogonalSubgroup J)]
  [T2Space ↥(specialLinearOrthogonalSubgroup J)]
  [CompactSpace ↥(specialLinearOrthogonalSubgroup J)]
  [ConnectedSpace ↥(specialLinearOrthogonalSubgroup J)]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "M" => (A ⊓ K)
local notation "𝔨" => GroupLieAlgebra I ↥K
local notation "W" => LieAlgebra.Orthogonal.so J ℂ
local notation "WR" => LieAlgebra.Orthogonal.so J ℝ
local notation "sph[" ρ "]" => compactMultiplicityRepresentation (μ := ρ)
  (trivial_comp_cartan_inclusion A K)
set_option quotPrecheck false in
local notation "D[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
  (typeACompactWeylEquiv (ι := J)).toMonoidHom


section

variable (opp : J → J) (hopp : Function.Involutive opp)
  (p : κ ↪ J) (h : J → ℝ)
  (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
  (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
  (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : (specialLinearOrthogonalSubgroup J) ↦ g.val.val a b))
  (D : (GroupLieAlgebra I ↥(specialLinearOrthogonalSubgroup J)) ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so J ℝ)
  (hD : ∀ (η : ℝ → (specialLinearOrthogonalSubgroup J)) (_ : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1) a b,
    HasDerivAt (fun t ↦ (η t).val.val a b) ((D (rootCompactGenerator η h₀) : Matrix J J ℝ) a b) 0)
  (F : (LieAlgebra.Orthogonal.so J ℂ) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
  (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ) =
    Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
  (b : Basis J ℂ (J → ℂ))
  (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
    b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i))))
  (heig : ∀ i x,
    (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
    (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x)
  (e : κ → (Fin 2 ⊕ β) ≃ J)
  (he₀ : ∀ i, e i (.inl 0) = opp (p i)) (he₁ : ∀ i, e i (.inl 1) = p i)
  (γ : κ → ℝ → (specialLinearOrthogonalSubgroup J)) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (h₀ : ∀ i, γ i 0 = 1)
  (hγ : ∀ i t, (γ i t).val = specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation (e i) t))
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ (specialLinearOrthogonalSubgroup J) V) [IsIrreducible ρ]
  (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
  [Nontrivial (CompactMultiplicity (specialLinearDiagonalCartan J) (specialLinearOrthogonalSubgroup J)
    (Representation.trivial ℂ ↥(specialLinearDiagonalCartan J ⊓ specialLinearOrthogonalSubgroup J) ℂ) ρ)]

include hh hinj hpos hsurj hEntry hD hF hb heig he₀ he₁ hs h₀ hγ hρ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- In the paired matrix coordinates, a nonzero spherical multiplicity
at level at most two is irreducible and is either trivial or a two-row
deletion representation in the indicated degree range.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem typeA_sphericalMultiplicity_classEquiv_of_pairedPlaneRotations
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h₀ i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    IsIrreducible sph[ρ] ∧ (sph[ρ] = 1 ∨
      ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧ Nonempty (Representation.Equiv sph[ρ] D[k])) := by
  exact typeA_sphericalMultiplicity_of_compact_classification ρ
    (typeA_sphericalCompact_exhaustion_of_pairedPlaneRotations opp hopp p h hh hinj hpos hsurj
      hEntry D hD F hF b hb heig e he₀ he₁ γ hs h₀ hγ hV ρ hρ hl)

/-- Once the paired matrix coordinates are chosen, the actual disjoint
coordinate-plane rotations supply all spectral hypotheses for individual
spherical irreducibility. Only the level bounds on those rotations enter
the argument. The comparison of the real compact Lie algebra with the
skew matrices is required to preserve the matrix derivatives.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem typeA_sphericalMultiplicity_irreducible_of_pairedPlaneRotations
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h₀ i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    IsIrreducible (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K)) :=
  (typeA_sphericalMultiplicity_classEquiv_of_pairedPlaneRotations opp hopp p h hh hinj
    hpos hsurj hEntry D hD F hF b hb heig e he₀ he₁ γ hs h₀ hγ hV ρ hρ hl).1

end

end Langlands.RealCoveringGroups
