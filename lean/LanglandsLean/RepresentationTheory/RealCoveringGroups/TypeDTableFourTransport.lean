import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSphericalMultiplicityTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductCartanKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityDualInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalCayleyChart

/-! # Transport of ABPTV Table 4 along the spin projection -/

noncomputable section

open Matrix Module Representation Set
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

local instance (priority := 25) typeDTransportModuleReal {X : Type*} [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
local instance (priority := 25) typeDTransportScalarTower {X : Type*} [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 25000

section SpinProjection

variable {G : Type} [Group G]
  {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]
  {E H η : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

local notation "O" => (Matrix.specialOrthogonalGroup J ℝ : Type)
local notation "S" => (LieAlgebra.Orthogonal.so J ℝ).toSubmodule
local notation "Iₖ" => (ModelWithCorners.prod 𝓘(ℝ, ↥S) 𝓘(ℝ, ↥S))
local notation "K₀" => (O × O)
local notation "N₀" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
set_option quotPrecheck false in
local notation "M₀" => (typeD_splitWeylAction (J := J)).ker
set_option quotPrecheck false in
local notation "sph[" τ "]" => normalizerMultiplicityRepresentation M₀
  ((τ).comp (N₀).subtype) (Representation.trivial ℂ (N₀ : Type) ℂ)

set_option maxHeartbeats 1700000 in
/-- Transport of a specified row along the spin projection, with the same
normalizer quotient for every compact type. -/
theorem exists_typeD_petite_pullback_of_spin_projection
    (A K : Subgroup G) [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    (f : G →* (Matrix (J ⊕ J) (J ⊕ J) ℝ)ˣ)
    (hA : ∀ x : G, x ∈ A ↔
      (f x : Matrix (J ⊕ J) (J ⊕ J) ℝ) ∈ orthogonalSplitCartanMatrices (Function.Embedding.refl J))
    (hdir : ∀ t : J → ℝ, ∃ a : A,
      (f a.val : Matrix (J ⊕ J) (J ⊕ J) ℝ).toBlocks₁₂ =
        orthogonalProductSplitDiagonal (Function.Embedding.refl J) t)
    (c : K →* K₀) (hc : Function.Surjective c) (hs : ContMDiff I Iₖ ∞ c)
    (hblock : ∀ k : K, (f k.val : Matrix (J ⊕ J) (J ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (γ : η → ℝ → K) (hγ₀ : ∀ i, γ i 0 = 1) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) :
    let N := K ⊓ Subgroup.normalizer (A : Set G)
    let Z := fun i ↦ rootCompactGenerator (I := I) (γ i) (hγ₀ i)
    let Z₀ := fun i ↦ rootCompactGenerator (I := Iₖ) (c ∘ γ i) (by simp [hγ₀])
    ∃ q : (↥N ⧸ A.subgroupOf N) ≃* (↥N₀ ⧸ M₀),
      (∀ (g : N) (n : N₀), c (Subgroup.inclusion inf_le_left g) = n.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk n) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (hV : Module.Finite ℂ V)
        (ρ : Representation ℂ K₀ V) (hρ : IsSmoothFiniteRepresentation (I := Iₖ) hV ρ),
        Representation.IsIrreducible ρ →
        HasRepresentationLevelAtMost hV ρ hρ Z₀ 2 →
        Representation.IsIrreducible (ρ.comp c) ∧
          HasRepresentationLevelAtMost hV (ρ.comp c) (hρ.comp c hs) Z 2 ∧
          Nonempty (Representation.Equiv
            (compactMultiplicityRepresentation (μ := ρ.comp c) (trivial_comp_cartan_inclusion A K))
            ((sph[ρ]).comp q.toMonoidHom)) := by
  intro N Z Z₀
  obtain ⟨q, hq, hmult⟩ :=
    exists_orthogonalProductSphericalMultiplicityEquiv_all_of_preimage A K
      (Function.Embedding.refl J) f hA hdir c hc hblock typeD_splitWeylAction
      (fun g ↦ typeD_splitWeylAction_mem_ker_iff_cartan g)
  refine ⟨q, hq, ?_⟩
  intro V _ _ hV ρ hρ hi hl
  obtain ⟨F⟩ := hmult V ρ
  exact ⟨(irreducible_comp_surjective_iff c hc ρ).mpr hi,
    hasRepresentationLevelAtMost_comp_of_restricted_rotations hV ρ hρ c hs id
      (fun i ↦ c ∘ γ i) γ (fun i ↦ hs.comp (hγ i)) hγ (fun i ↦ by simp [hγ₀])
      hγ₀ (fun _ _ ↦ rfl) 2 hl, ⟨F.symm⟩⟩

end SpinProjection

section Petite

variable {G E H η : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- A smooth irreducible compact type belongs to the spherical petite set
if its spherical multiplicity is nonzero and its level is at most two. -/
theorem compactTypeMk_mem_sphericalPetiteCompactTypes_of_multiplicity
    (A K : Subgroup G) [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [CompactSpace K] [Finite ↥(A ⊓ K)]
    (Z : η → GroupLieAlgebra I K) (τ : FDRep ℂ K)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (hi : Representation.IsIrreducible τ.ρ)
    (hl : HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2)
    (hm : Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) τ.ρ)) :
    compactTypeMk τ hτ hi ∈ petiteCompactTypes A K Z (Representation.trivial ℂ ↥(A ⊓ K) ℂ) := by
  classical
  let δ := Representation.trivial ℂ ↥(A ⊓ K) ℂ
  let ψ := τ.ρ.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K))
  let : Nontrivial (IntertwiningMap ψ δ) := hm
  let : Fintype ↥(A ⊓ K) := Fintype.ofFinite _
  obtain ⟨f, hf⟩ := exists_ne (0 : IntertwiningMap ψ δ)
  obtain ⟨j, hj⟩ := exists_trivial_intertwiner_of_invariant_functional ↥(A ⊓ K) ψ f hf
  exact (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ τ hτ hi).mpr
    ⟨(hasCompactTypeLevelAtMost_mk Z 2 τ hτ hi).mpr hl, j, hj⟩

end Petite


end Langlands.RealCoveringGroups

