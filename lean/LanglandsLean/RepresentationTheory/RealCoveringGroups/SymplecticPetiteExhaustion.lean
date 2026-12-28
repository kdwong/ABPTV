import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticPetiteTable

/-!
# Exhaustion and detection for the linear symplectic petite table

Home entry: `unitary_shimura.spherical_petite_compact_exhaustion`.
The existing highest-weight exhaustion identifies every spherical petite
compact representation with a weight in Lemma 12.4. Detection follows
directly from Theorem 13.23, including the trivial compact representation.
-/

noncomputable section

set_option quotPrecheck false

open Matrix Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] complexModuleReal complexModuleScalarTower

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E H η : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup (Fin n))]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup (Fin n))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin n))]
  [CompactSpace ↥(symplecticOrthogonalSubgroup (Fin n))]

local notation "J" => Fin n
local notation "K" => symplecticOrthogonalSubgroup J
local notation "A" => symplecticDiagonalMatrixSubgroup J
local notation "L" => Matrix J J ℂ
local notation "β" => (typeCCompactCoordinatePhase (ι := J))
local notation "Z" => (fun i : J ↦ rootCompactGenerator (I := I) (β i)
  (typeCCompactCoordinatePhase_zero i))

local notation "𝔨" => GroupLieAlgebra I K

section Connected

variable [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin n))]

set_option maxHeartbeats 500000
/-- Every spherical petite compact representation has one of the three
highest weights in Lemma 12.4; degree zero includes the trivial type.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem symplectic_spherical_petite_highestWeight_exhaustion
  (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
  (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
  (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
  (α : ∀ i j : J, i ≠ j → ℝ → K)
  (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
  (h0α : ∀ i j hij, α i j hij 0 = 1)
  (hα : ∀ i j hij t, (α i j hij t).val =
    symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
  (R : η → 𝔨)
  (hphase : ∀ i, ∃ a, R a = Z i ∨ R a = -Z i)
  (hshort : ∀ i j hij, ∃ a,
    R a = rootCompactGenerator (I := I) (α i j hij) (h0α i j hij) ∨
      R a = -rootCompactGenerator (I := I) (α i j hij) (h0α i j hij))

    (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (hi : Representation.IsIrreducible τ.ρ)
    (hpet : compactTypeMk (I := I) τ hτ hi ∈
      petiteCompactTypes A K (IK := I) R (Representation.trivial ℂ ↥(A ⊓ K) ℂ)) :
    ∃ m, IsSymplecticRelevantWeight m ∧
      HasSymplecticCompactHighestWeight (I := I) e τ hτ m := by
  let : Representation.IsIrreducible τ.ρ := hi
  obtain ⟨hl, j, hj⟩ :=
    (compactTypeMk_mem_petiteCompactTypes_iff A K (IK := I) R
      (Representation.trivial ℂ ↥(A ⊓ K) ℂ) τ hτ hi).mp hpet
  have hlevel : HasRepresentationLevelAtMost (I := I) inferInstance τ.ρ hτ R 2 :=
    (hasCompactTypeLevelAtMost_mk (I := I) R 2 τ hτ hi).mp hl
  let : Finite ↥(A ⊓ K) := finite_typeCCompactCartanIntersection
  have hf := compactMultiplicity_nontrivial_of_trivial_occurrence A K τ.ρ j hj
  exact exists_symplecticRelevantWeight_of_spherical_phase_bounds (I := I) τ hτ e he hs
    (fun i ↦ representationLevel_bound_of_generator_sign (I := I) inferInstance τ.ρ hτ R 2
      hlevel (Z i) (hphase i)) α hsα h0α hα
    (fun i j hij ↦ representationLevel_bound_of_generator_sign (I := I) inferInstance τ.ρ hτ R 2
      hlevel _ (hshort i j hij)) hf

/-- Nonnegativity on the displayed symplectic family implies
nonnegativity on the full spherical petite family.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem symplectic_petite_nonnegative_of_table_exhaustion
  (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
  (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
  (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
  (α : ∀ i j : J, i ≠ j → ℝ → K)
  (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
  (h0α : ∀ i j hij, α i j hij 0 = 1)
  (hα : ∀ i j hij t, (α i j hij t).val =
    symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
  (R : η → 𝔨)
  (hphase : ∀ i, ∃ a, R a = Z i ∨ R a = -Z i)
  (hshort : ∀ i j hij, ∃ a,
    R a = rootCompactGenerator (I := I) (α i j hij) (h0α i j hij) ∨
      R a = -rootCompactGenerator (I := I) (α i j hij) (h0α i j hij))

    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ K V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (P : Set (FDRep ℂ K))
    (hP : ∀ τ, τ ∈ P ↔ ∃ hτ hi,
      compactTypeMk (I := I) τ hτ hi ∈ petiteCompactTypes A K (IK := I) R
        (Representation.trivial ℂ ↥(A ⊓ K) ℂ))
    (h : IsNonnegativeOnSymplecticPetiteFamily (I := I) e π b) :
    IsNonnegativeOnCompactFamily P π b := by
  intro τ hτP
  obtain ⟨hτ, hi, hpet⟩ := (hP τ).mp hτP
  exact h τ hτ hi
    (symplectic_spherical_petite_highestWeight_exhaustion e he hs α hsα h0α hα
      R hphase hshort τ hτ hi hpet)

end Connected

local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "N" => (show Subgroup Sp from K ⊓ Subgroup.normalizer (A : Set Sp))
local notation "W" => (↥N ⧸ (A).subgroupOf N)
local notation "T[" k "]" => (signedSubsetRepresentation (ι := J) k).comp
  (typeCCompactWeylEquiv (ι := J)).toMonoidHom
local notation "T₂[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
  (SemidirectProduct.rightHom.comp (typeCCompactWeylEquiv (ι := J)).toMonoidHom)

set_option backward.isDefEq.respectTransparency false in
/-- ABPTV Lemma 12.4 for the linear split symplectic group. The signed
rows have Weyl modules indexed by $((n-k),(k))$. The balanced rows have
inflated two-row modules indexed by $(n-k,k)$, including the trivial
module in degree zero. Detection uses the admitted Theorem 13.23 on the
full spherical petite family. Every spherical petite compact type is proved to occur in the displayed
family by the preceding highest-weight exhaustion.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem lemma12_4_proved_with_theorem13_23
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
    (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h₀ : ∀ a, γ a 0 = 1)
    (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
    (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (q a) -
        (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a))))
    {L₀ V : Type*} [LieRing L₀] [LieAlgebra ℝ L₀] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (σ : L₀ →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ ρ.invariants = 1) (v : ρ.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm ρ σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (P : Set (FDRep ℂ K))
    (hP : ∀ τ, τ ∈ P ↔ ∃ hτ hi,
      compactTypeMk τ hτ hi ∈ petiteCompactTypes A K (IK := I) (fun a ↦ rootCompactGenerator (I := I) (γ a) (h₀ a)) (Representation.trivial ℂ ↥(A ⊓ K) ℂ))
    (h13_23 : IsNonnegativeOnCompactFamily P ρ B → IsUnitarizable ρ σ)
    (α : ∀ i j : J, i ≠ j → ℝ → K)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hphase : ∀ i, ∃ a, rootCompactGenerator (I := I) (γ a) (h₀ a) = Z i ∨
      rootCompactGenerator (I := I) (γ a) (h₀ a) = -Z i)
    (hshort : ∀ i j hij, ∃ a,
      rootCompactGenerator (I := I) (γ a) (h₀ a) = rootCompactGenerator (I := I) (α i j hij) (h0α i j hij) ∨
      rootCompactGenerator (I := I) (γ a) (h₀ a) = -rootCompactGenerator (I := I) (α i j hij) (h0α i j hij)) :
    (∀ positive k, k ≤ n →
      IsSymplecticPetiteTableEntry (I := I) e (fun a ↦ rootCompactGenerator (I := I) (γ a) (h₀ a)) (symplecticEvenHighestWeight positive k) T[k]) ∧
    (∀ k, 2 * (k + 1) ≤ n →
      IsSymplecticPetiteTableEntry (I := I) e (fun a ↦ rootCompactGenerator (I := I) (γ a) (h₀ a)) (symplecticBalancedHighestWeight (k + 1)) T₂[k]) ∧
    IsSymplecticPetiteTableEntry (I := I) e (fun a ↦ rootCompactGenerator (I := I) (γ a) (h₀ a)) (symplecticBalancedHighestWeight 0)
      (Representation.trivial ℂ W ℂ) ∧
    (IsUnitarizable ρ σ ↔ IsNonnegativeOnSymplecticPetiteFamily (I := I) e ρ B) := by
  letI : ConnectedSpace ↥K :=
    connectedSpace_symplecticOrthogonalSubgroup_of_continuous_entries
      (fun i j ↦ (hEntry i j).continuous)
  refine ⟨fun s k hk ↦
      (exists_symplecticEven_petite_with_signedSubset_phaseBounds e he hEntry hβ γ hγ h₀ p q hpq c hc hExp s k hk).toTableEntry,
    fun k hk ↦
      (exists_symplecticBalanced_petite_with_twoRow_phaseBounds e he hEntry hβ γ hγ h₀ p q hpq c hc hExp k hk).toTableEntry,
    exists_symplecticZero_petite_with_trivialWeyl e he hEntry hβ γ hγ h₀ p q hpq c hc hExp, ?_⟩
  refine ⟨?_, fun h ↦ h13_23 ?_⟩
  · intro hunit τ hτ hi hm x hx
    by_cases hx₀ : x = 0
    · simp [hx₀]
    · let : IsTopologicalGroup ↥K := topologicalGroup_of_lieGroup (I := I) (n := ∞)
      exact (sphericalHermitianForm_pos_def_of_isUnitarizable ρ σ
        (isSemisimpleRepresentation_of_smoothLocallyFinite ρ hρ) hirr hsph v hv B hB hpos
        hunit x hx₀).le
  · exact symplectic_petite_nonnegative_of_table_exhaustion e he hβ α hsα h0α hα
      (fun a ↦ rootCompactGenerator (I := I) (γ a) (h₀ a)) hphase hshort ρ B P hP h

end Langlands.RealCoveringGroups
