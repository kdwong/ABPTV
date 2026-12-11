import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCExteriorTensorWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPhaseWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedFiniteRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowDeletionSelfDual
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMixedExteriorTensor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRestrictionIntertwining

/-! # Realization of inflated two-row classes in type C -/

noncomputable section

open Module Representation Set
open scoped BigOperators Manifold ContDiff TensorProduct Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] canonicalComplexRealModule canonicalComplexScalarTower
attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

local notation "A" => symplecticDiagonalMatrixSubgroup ι
local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "N" => (symplecticOrthogonalSubgroup ι ⊓ Subgroup.normalizer
  (symplecticDiagonalMatrixSubgroup ι : Set (Matrix.symplecticGroup ι ℝ)))
local notation "D" => (symplecticDiagonalMatrixSubgroup ι).subgroupOf N
local notation "q" => SemidirectProduct.rightHom.comp (typeCCompactWeylEquiv (ι := ι)).toMonoidHom
local notation "W[" k "]" => (⋀[ℂ]^k (ι → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "r[" k "]" => symplecticCompactMixedExteriorTensorRepresentation (ι := ι) k
local notation "T[" k "]" => ((twoRowDeletionKernel (ι := ι) k).toRepresentation.comp q)

local instance typeCTwoRowTensorComplexModule (j : ℕ) : Module ℂ V[j] :=
  TensorProduct.instModule
local instance typeCTwoRowTensorAddCommGroup (j : ℕ) : AddCommGroup V[j] :=
  Module.addCommMonoidToAddCommGroup ℂ
/-- The spherical multiplicity of the mixed exterior contraction kernel
is the two-row deletion representation inflated to the compact Weyl group.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
def typeCCompactMixedContractionKernelSphericalEquiv (k : ℕ) :
    Representation.Equiv
      (compactMultiplicityRepresentation
        (μ := (typeC_mixedExteriorTensorContraction (ι := ι) k).ker.toRepresentation)
        (trivial_comp_cartan_inclusion A KC)) T[k] :=
  typeCCompactSphericalEquiv_of_fixedEquiv _ (twoRowDeletionKernel (ι := ι) k).toRepresentation
    q (twoRowDeletionKernelSelfDual k) (typeCCompactMixedContractionKernelFixedEquiv k)

/-- If twice the exterior degree is at most the number of coordinates,
the spherical multiplicity of the mixed contraction kernel is irreducible.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem typeCCompactMixedContractionKernelSpherical_irreducible (k : ℕ)
    (hk : 2 * (k+1) ≤ Fintype.card ι) :
    IsIrreducible (compactMultiplicityRepresentation
      (μ := (typeC_mixedExteriorTensorContraction (ι := ι) k).ker.toRepresentation)
      (trivial_comp_cartan_inclusion A KC)) := by
  have hq : Function.Surjective (q : _ →* Equiv.Perm ι) := by
    intro σ
    obtain ⟨w, hw⟩ := (typeCCompactWeylEquiv (ι := ι)).surjective (SemidirectProduct.inr σ)
    refine ⟨w, ?_⟩
    change ((typeCCompactWeylEquiv (ι := ι)) w).right = σ
    rw [hw]
    rfl
  have ht : IsIrreducible T[k] := (irreducible_comp_surjective_iff q hq _).mpr
    (twoRowDeletionKernel_irreducible hk)
  letI := ht
  exact irreducible_of_representationEquiv (typeCCompactMixedContractionKernelSphericalEquiv k)

variable {κ E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)]
  [CompactSpace ↥(symplecticOrthogonalSubgroup ι)] [T2Space ↥(symplecticOrthogonalSubgroup ι)]

set_option maxHeartbeats 1400000 in
/-- Every positive-degree inflated two-row class occurs in the spherical
petite Weyl constituent set for the smooth compact normalized root exponentials.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem twoRowDeletionWeylType_mem_typeCSphericalPetiteWeylConstituents
    (k : ℕ) (hcard : 2 * (k + 1) ≤ Fintype.card ι)
    (hEntry : ∀ i l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val i l))
    (γ : κ → ℝ → KC) (hs : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h0 : ∀ a, γ a 0 = 1)
    (p l : κ → ι ⊕ ι) (hpl : ∀ a, p a ≠ l a)
    (c : κ → ℝ) (hc : ∀ a, c a ≠ 0)
    (hγ : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (l a) -
        (c a)⁻¹ • symplecticMatrixRootVector (l a) (p a)))) :
    ∃ hT : Representation.IsIrreducible T[k], weylTypeMk A KC (FDRep.of T[k]) hT ∈
      petiteWeylConstituents A KC (fun a ↦ rootCompactGenerator (I := I) (γ a) (h0 a))
        (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) := by
  let : Finite ↥(A ⊓ KC) := finite_typeCCompactCartanIntersection
  have hq : Function.Surjective q :=
    SemidirectProduct.rightHom_surjective.comp (typeCCompactWeylEquiv (ι := ι)).surjective
  have hT : Representation.IsIrreducible T[k] := (irreducible_comp_surjective_iff q hq _).mpr
    (twoRowDeletionKernel_irreducible hcard)
  refine ⟨hT, ?_⟩
  letI hV : Module.Finite ℂ V[k+1] := Module.Finite.of_basis
    (Basis.tensorProduct ((Pi.basisFun ℂ ι).exteriorPower (k + 1))
      ((Pi.basisFun ℂ ι).exteriorPower (k + 1)))
  obtain ⟨h, hlevel⟩ := exists_smooth_level_two_symplecticCompactMixedExteriorTensor
    (k + 1) hV hEntry γ hs h0
    (fun a ↦ typeCCompactRootRotation_exteriorWeights (k + 1) (p a) (l a) (hpl a)
      (γ a) (c a) (hc a) (hγ a))
  let B := (typeC_mixedExteriorTensorContraction (ι := ι) k).ker
  let hB : Module.Finite ℂ B.toSubmodule := inferInstance
  let i : IntertwiningMap B.toRepresentation r[k+1] :=
    ⟨B.toSubmodule.subtype, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  let hBsm := isSmoothFiniteRepresentation_of_injective_intertwining hV hB
    r[k+1] B.toRepresentation h i.toLinearMap Subtype.val_injective (i.isIntertwining _ _)
  have hBlevel := hlevel.of_injective_intertwining i Subtype.val_injective
    (hW := hB) (hτ := hBsm)
  exact weylTypeMk_mem_sphericalPetiteWeylConstituents_of_level A KC
    B.toRepresentation hB hBsm _ hBlevel T[k] hT
    (typeCCompactMixedContractionKernelSphericalEquiv k)

section HighestWeights

variable [FiniteDimensional ℝ E] [I.Boundaryless]

local notation "𝔨" => GroupLieAlgebra I KC
local notation "L" => Matrix ι ι ℂ
local notation "M" => (A ⊓ KC)
local notation "W" => (↥N ⧸ D)
local notation "δ" => Representation.trivial ℂ ↥M ℂ
local notation "F[" ρ "]" => compactMultiplicityRepresentation (μ := ρ)
  (trivial_comp_cartan_inclusion A KC)
local notation "Z" => fun i : ι ↦ rootCompactGenerator (I := I)
  (typeCCompactCoordinatePhase i) (typeCCompactCoordinatePhase_zero i)

-- Deliberately unmarked: this is the orbit differential expressed through
-- the given identification with the matrix Lie algebra.
abbrev typeCMatrixDifferential (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    L →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom

section PhaseDifferential

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

omit [CompactSpace ↥KC] in
/-- The transported diagonal matrix unit acts by the imaginary phase differential. -/
theorem typeC_matrixDifferential_diagonal
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1) (i : ι) (v : V) :
    ((complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom)
      (Matrix.single i i 1) v = Complex.I • finiteRepresentationDifferential hV ρ hρ (Z i) v := by
  change complexifiedFiniteRepresentationLieHom hV ρ hρ (e.symm (Matrix.single i i 1)) v = _
  rw [← he i, e.symm_apply_apply]
  rfl

end PhaseDifferential

/-- A smooth compact representation has highest weight $m$ if it
contains a nonzero vector of diagonal weight $m$ annihilated by the
strictly upper triangular matrix units. -/
abbrev HasSymplecticCompactHighestWeight (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L) (τ : FDRep ℂ KC)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (m : ι → ℤ) : Prop :=
  HasDifferentialHighestWeight inferInstance τ.ρ hτ (fun i ↦ e.symm (Matrix.single i i 1))
    (fun i j ↦ e.symm (Matrix.single i j 1)) (· < ·) (fun i ↦ (m i : ℂ))

/-- A row specifies a highest weight, a petite compact type containing the
trivial character of $M$, and an equivalence of the entire multiplicity
representation with the indicated Weyl module. -/
def IsSymplecticPetiteTableEntry {X : Type*} [AddCommGroup X] [Module ℂ X]
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L) {η : Type*} (rootTangents : η → 𝔨)
    (m : ι → ℤ) (t : Representation ℂ W X) : Prop :=
  ∃ (τ : FDRep ℂ KC) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (hi : Representation.IsIrreducible τ.ρ),
    HasSymplecticCompactHighestWeight (I := I) e τ hτ m ∧
    compactTypeMk τ hτ hi ∈ petiteCompactTypes A KC (IK := I) rootTangents δ ∧
    Nonempty ((F[τ.ρ]).Equiv t)

-- Deliberately unmarked: this retains the ordinary table conclusions together
-- with the diagonal eigenvalue bounds used in the determinant-twist argument.
/-- A table representative with integral diagonal eigenvalues between the
specified lower and upper bounds, in addition to the original table conclusions. -/
def IsSymplecticPhaseBoundedPetiteTableEntry {X : Type*} [AddCommGroup X] [Module ℂ X]
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L) {η : Type*} (R : η → 𝔨)
    (m : ι → ℤ) (t : Representation ℂ W X) (lower upper : ℤ) : Prop :=
  ∃ (τ : FDRep ℂ KC) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (hi : Representation.IsIrreducible τ.ρ),
    HasSymplecticCompactHighestWeight e τ hτ m ∧
    compactTypeMk τ hτ hi ∈ petiteCompactTypes A KC (IK := I) R δ ∧
    Nonempty ((F[τ.ρ]).Equiv t) ∧
    ∀ i z, (typeCMatrixDifferential e _ τ.ρ hτ (Matrix.single i i 1)).HasEigenvalue z →
      ∃ a : ℤ, lower ≤ a ∧ a ≤ upper ∧ z = (a : ℂ)

/-- Forgetting the phase bounds preserves every ordinary table conclusion. -/
theorem IsSymplecticPhaseBoundedPetiteTableEntry.toTableEntry
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    {e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L} {η : Type*} {R : η → 𝔨}
    {m : ι → ℤ} {t : Representation ℂ W X} {lower upper : ℤ}
    (H : IsSymplecticPhaseBoundedPetiteTableEntry e R m t lower upper) :
    IsSymplecticPetiteTableEntry e R m t := by
  obtain ⟨τ, hs, hi, hw, hp, hf, _⟩ := H
  exact ⟨τ, hs, hi, hw, hp, hf⟩

end HighestWeights

end Langlands.RealCoveringGroups
