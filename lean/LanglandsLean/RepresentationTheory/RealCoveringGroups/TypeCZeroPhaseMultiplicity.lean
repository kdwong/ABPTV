import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticPetiteTable

/-! # Spherical multiplicity irreducibility from the symplectic table -/

noncomputable section

open Matrix Module Representation Set
open scoped Manifold ContDiff TensorProduct MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup (Fin n))]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup (Fin n))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [CompactSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [IsTopologicalGroup ↥(symplecticOrthogonalSubgroup (Fin n))]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "J" => Fin n
local notation "KC" => symplecticOrthogonalSubgroup (Fin n)
local notation "AC" => symplecticDiagonalMatrixSubgroup (Fin n)
local notation "𝔨" => GroupLieAlgebra I KC
local notation "L" => Matrix (Fin n) (Fin n) ℂ
local notation "β" => (typeCCompactCoordinatePhase (ι := Fin n))
local notation "Z" => (fun i : Fin n ↦ rootCompactGenerator (I := I) (β i)
  (typeCCompactCoordinatePhase_zero i))

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance : LieGroup I (minSmoothness ℝ 3) ↥(symplecticOrthogonalSubgroup (Fin n)) :=
  LieGroup.of_le (n := ∞) ENat.LEInfty.out

local notation "F[" r "]" => compactMultiplicityRepresentation (μ := r)
  (trivial_comp_cartan_inclusion AC KC)

/-- Highest-weight uniqueness identifies the full spherical multiplicity
with the irreducible Weyl representation in the symplectic table. -/
private theorem irreducible_of_relevant_highestWeight
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (τ : FDRep ℂ KC) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    [Representation.IsIrreducible τ.ρ] (m : J → ℤ)
    (hm : IsSymplecticRelevantWeight m) (hw : HasSymplecticCompactHighestWeight e τ hτ m) :
    Representation.IsIrreducible F[τ.ρ] := by
  rcases hm with ⟨positive, k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · have H := exists_symplecticEven_petite_with_signedSubset_phaseBounds e he hEntry hs
      (fun a : Empty ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim)
      (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) positive k hk
    obtain ⟨f⟩ := typeC_sphericalMultiplicity_equiv_of_highestWeight_table e τ hτ hw H.toTableEntry
    exact (irreducible_equiv_iff f).mpr
      ((irreducible_comp_surjective_iff _ (typeCCompactWeylEquiv (ι := J)).surjective _).mpr
        (signedSubsetRepresentation_irreducible k (by simpa using hk)))
  · cases k with
    | zero =>
      have H := exists_symplecticZero_petite_with_trivialWeyl e he hEntry hs
        (fun a : Empty ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim)
        (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim)
      obtain ⟨f⟩ := typeC_sphericalMultiplicity_equiv_of_highestWeight_table e τ hτ hw H
      exact (irreducible_equiv_iff f).mpr trivialComplexRepresentation_irreducible
    | succ k =>
      have H := exists_symplecticBalanced_petite_with_twoRow_phaseBounds e he hEntry hs
        (fun a : Empty ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim)
        (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) k hk
      obtain ⟨f⟩ := typeC_sphericalMultiplicity_equiv_of_highestWeight_table e τ hτ hw H.toTableEntry
      let qW := (SemidirectProduct.rightHom : SignedPermutation J →* Equiv.Perm J).comp
        (typeCCompactWeylEquiv (ι := J)).toMonoidHom
      have hq : Function.Surjective qW :=
        SemidirectProduct.rightHom_surjective.comp (typeCCompactWeylEquiv (ι := J)).surjective
      exact (irreducible_equiv_iff f).mpr
        ((irreducible_comp_surjective_iff qW hq _).mpr
          (twoRowDeletionKernel_irreducible (ι := J) (k := k) (by simpa using hk)))

set_option maxHeartbeats 1600000 in
/-- The symplectic highest-weight exhaustion and table give irreducibility
of the full spherical multiplicity under the coordinate level bounds.

Blueprint: unitary_shimura.type_c_spherical_multiplicity_from_table
-/
theorem typeC_sphericalMultiplicity_irreducible_of_spherical_phase_bounds
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ (Z i)).HasEigenvalue z → ‖z‖ ≤ 2)
    (α : ∀ i j : J, i ≠ j → ℝ → KC)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hfixed : Representation.invariants
      (ρ.comp (Subgroup.inclusion (inf_le_right : AC ⊓ KC ≤ KC))) ≠ ⊥) :
    Representation.IsIrreducible F[ρ] := by
  let := hV
  letI : Finite ↥(AC ⊓ KC) := finite_typeCCompactCartanIntersection
  letI : Fintype ↥(AC ⊓ KC) := Fintype.ofFinite _
  obtain ⟨u, hu, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hfixed
  letI : Nontrivial (CompactMultiplicity AC KC
      (Representation.trivial ℂ ↥(AC ⊓ KC) ℂ) ρ) :=
    nontrivial_trivial_intertwiningMap_of_fixed _ u hu₀ hu
  let W := Fin (Module.finrank ℂ V) → ℂ
  let f : V ≃ₗ[ℂ] W := (Module.finBasis ℂ V).equivFun
  let σ : Representation ℂ KC W := (f.conjAlgEquiv ℂ).toMonoidHom.comp ρ
  let b : Representation.Equiv σ ρ := Representation.Equiv.mk f.symm (fun g ↦ by
    apply LinearMap.ext
    intro x
    change f.symm (f (ρ g (f.symm x))) = _
    exact f.symm_apply_apply _)
  let hW : Module.Finite ℂ W := inferInstance
  letI : Representation.IsIrreducible σ := irreducible_of_representationEquiv b
  letI : Representation.IsIrreducible (FDRep.of σ).ρ := by
    simpa only [FDRep.of_ρ'] using (inferInstance : Representation.IsIrreducible σ)
  have hσ : IsSmoothFiniteRepresentation (I := I) hW σ :=
    isSmoothFiniteRepresentation_of_representationEquiv hρ b.symm
  let fm : (F[σ]).Equiv F[ρ] :=
    compactMultiplicityRepresentationCongr (trivial_comp_cartan_inclusion AC KC) b
  have hfσ : Nontrivial (CompactMultiplicity AC KC
      (Representation.trivial ℂ ↥(AC ⊓ KC) ℂ) σ) := fm.toLinearEquiv.toEquiv.nontrivial
  have hspec (X : 𝔨) (z : ℂ) :
      (imaginaryFiniteRepresentationDifferential hW σ hσ X).HasEigenvalue z ↔
        (imaginaryFiniteRepresentationDifferential hV ρ hρ X).HasEigenvalue z :=
    hasEigenvalue_iff_of_intertwining_equiv b.toLinearEquiv _ _
      (imaginaryFiniteRepresentationDifferential_intertwines hW hV σ ρ hσ hρ b X) z
  obtain ⟨m, hm, hw⟩ := exists_symplecticRelevantWeight_of_spherical_phase_bounds
    (FDRep.of σ) hσ e he hs (fun i z hz ↦ hl i z ((hspec (Z i) z).mp hz))
    α hsα h0α hα (fun i j hij z hz ↦ hlα i j hij z
      ((hspec (rootCompactGenerator (α i j hij) (h0α i j hij)) z).mp hz)) hfσ
  exact (irreducible_equiv_iff fm).mp
    (irreducible_of_relevant_highestWeight hEntry e he hs (FDRep.of σ) hσ m hm hw)

end Langlands.RealCoveringGroups
