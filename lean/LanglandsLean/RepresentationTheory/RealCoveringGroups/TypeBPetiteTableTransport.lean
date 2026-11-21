import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFourTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSphericalMultiplicityTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalNegativeFactorLevel

/-! # Pullback of the odd orthogonal spherical petite table to the spin compact group -/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley Matrix.Norms.Operator

variable {G E H η J : Type} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [Fintype J] [LinearOrder J] [Nonempty J]


set_option quotPrecheck false

local notation "P" => Unit ⊕ J
local notation "e" => (Function.Embedding.inr : J ↪ P)
local notation "SO[" L "]" => (Matrix.specialOrthogonalGroup L ℝ : Type _)
local notation "Kₘ" => (SO[P] × SO[J])
local notation "𝔬[" L "]" => ↥(LieAlgebra.Orthogonal.so L ℝ).toSubmodule
local notation "Iₘ" => ModelWithCorners.prod 𝓘(ℝ, 𝔬[P]) 𝓘(ℝ, 𝔬[J])
local notation "Nₘ" => orthogonalProductSplitNormalizer e
set_option quotPrecheck false in
local notation "Mₘ" => (orthogonalProductSplitWeylAction e).ker

local instance (priority := 25) typeBPetiteTransportRealModule {X : Type*} [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
local instance (priority := 25) typeBPetiteTransportScalarTower {X : Type*} [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 3200000 in
/-- Under the compact spin projection in split coordinates, the
odd orthogonal spherical petite table pulls back with its full Weyl
multiplicities. The same quotient is used for all three rows.

Blueprint: unitary_shimura.type_b_petite_table
-/
theorem exists_typeB_petiteTable_pullback
    (A K : Subgroup G) [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [CompactSpace K] [Finite ↥(A ⊓ K)]
    (f : G →* (Matrix (P ⊕ J) (P ⊕ J) ℝ)ˣ)
    (hmem : ∀ g, g ∈ A ↔ (f g : Matrix (P ⊕ J) (P ⊕ J) ℝ) ∈ orthogonalSplitCartanMatrices e)
    (hdir : ∀ t : J → ℝ, ∃ g : A,
      (f g.val : Matrix (P ⊕ J) (P ⊕ J) ℝ).toBlocks₁₂ = orthogonalProductSplitDiagonal e t)
    (c : K →* Kₘ) (hc : Function.Surjective c) (hd : IsLocalDiffeomorph I Iₘ ∞ c)
    (hblock : ∀ k : K, (f k.val : Matrix (P ⊕ J) (P ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (Z : η → GroupLieAlgebra I K) :
    let Zₘ := fun α ↦ LieGroups.homLieDifferential (I := I) (J := Iₘ) c (Z α)
    let N := K ⊓ Subgroup.normalizer (A : Set G)
    ∃ q : (↥N ⧸ A.subgroupOf N) ≃* (↥Nₘ ⧸ Mₘ),
      (∀ (g : N) (x : Nₘ), c (Subgroup.inclusion inf_le_left g) = x.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk x) ∧
      ∀ (τ : FDRep ℂ Kₘ) (hτ : IsSmoothFiniteRepresentation (I := Iₘ) inferInstance τ.ρ)
        (hi : Representation.IsIrreducible τ.ρ),
        HasRepresentationLevelAtMost inferInstance τ.ρ hτ Zₘ 2 →
        (let m := normalizerMultiplicityRepresentation Mₘ (τ.ρ.comp (Nₘ).subtype)
            (Representation.trivial ℂ Nₘ ℂ)
         IsIrreducible m) →
        let σ := FDRep.of (τ.ρ.comp c)
        ∃ (hσ : IsSmoothFiniteRepresentation (I := I) inferInstance σ.ρ)
          (hσi : Representation.IsIrreducible σ.ρ),
          HasRepresentationLevelAtMost inferInstance σ.ρ hσ Z 2 ∧
          compactTypeMk σ hσ hσi ∈
            petiteCompactTypes A K Z (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ∧
          Nonempty (Representation.Equiv
            (compactMultiplicityRepresentation (μ := σ.ρ) (trivial_comp_cartan_inclusion A K))
            ((normalizerMultiplicityRepresentation Mₘ (τ.ρ.comp (Nₘ).subtype)
              (Representation.trivial ℂ Nₘ ℂ)).comp q.toMonoidHom)) := by
  intro Zₘ N
  obtain ⟨q, hq, hmult⟩ := exists_orthogonalProductSphericalMultiplicityEquiv_all_of_preimage
    A K e f hmem hdir c hc hblock (orthogonalProductSplitWeylAction e)
    typeB_splitWeylAction_mem_ker_iff_cartan
  refine ⟨q, hq, fun τ hτ hi hl hirr ↦ ?_⟩
  let σ := FDRep.of (τ.ρ.comp c)
  have hσ : IsSmoothFiniteRepresentation (I := I) inferInstance σ.ρ := hτ.comp c hd.contMDiff
  have hσi : Representation.IsIrreducible σ.ρ :=
    (irreducible_comp_surjective_iff c hc τ.ρ).mpr hi
  obtain ⟨_, hlev⟩ :=
    exists_smooth_descend_level_iff_of_localDiffeomorph c hc hd inferInstance τ.ρ hσ Z 2
  obtain ⟨u⟩ := hmult τ τ.ρ
  let m := normalizerMultiplicityRepresentation Mₘ (τ.ρ.comp (Nₘ).subtype)
    (Representation.trivial ℂ Nₘ ℂ)
  let : IsIrreducible m := hirr
  let : Nontrivial (NormalizerMultiplicity Mₘ (τ.ρ.comp (Nₘ).subtype)
    (Representation.trivial ℂ Nₘ ℂ)) := IsSimpleModule.nontrivial ℂ[↥Nₘ ⧸ Mₘ] m.asModule
  have hm := u.injective.nontrivial
  exact ⟨hσ, hσi, hlev.mpr hl,
    compactTypeMk_mem_sphericalPetiteCompactTypes_of_multiplicity A K Z σ hσ hσi (hlev.mpr hl) hm,
    ⟨u.symm⟩⟩

end Langlands.RealCoveringGroups
