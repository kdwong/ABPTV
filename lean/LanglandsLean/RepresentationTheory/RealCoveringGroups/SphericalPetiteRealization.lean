import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactComponentCoinduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityDualInvariants

/-! # Realization of a spherical petite Weyl constituent

Home node: unitary_shimura.spherical_petite_realization.
-/

noncomputable section

open Representation
open scoped Manifold ContDiff MonoidAlgebra

namespace Langlands.RealCoveringGroups

variable {G E H ι : Type*} {V F : Type} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  (A K : Subgroup G) [TopologicalSpace ↥K] [ChartedSpace H ↥K]
  [LieGroup I ∞ ↥K] [CompactSpace ↥K] [T2Space ↥K]
  [Finite ↥(A ⊓ K)]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]

local instance (priority := 25) petiteRealizationRealModule
    (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X

local instance (priority := 25) petiteRealizationScalarTower
    (X : Type*) [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

local notation "M" => (A ⊓ K)
local notation "N" => (K ⊓ Subgroup.normalizer A)
set_option quotPrecheck false in
local notation "Q" => (↥N ⧸ A.subgroupOf N)
local notation "δ" => Representation.trivial ℂ ↥M ℂ
local notation "sph[" σ "]" =>
  compactMultiplicityRepresentation (μ := σ) (trivial_comp_cartan_inclusion A K)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The irreducible spherical Weyl multiplicity of a smooth compact
representation of level at most two occurs as the full multiplicity of a
petite compact type.

Blueprint: unitary_shimura.spherical_petite_realization
-/
theorem exists_petiteCompactType_of_irreducible_sphericalMultiplicity
    (μ : Representation ℂ K V) (hV : Module.Finite ℂ V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (Z : ι → GroupLieAlgebra I K) (hlevel : HasRepresentationLevelAtMost hV μ hμ Z 2)
    (t : Representation ℂ Q F) (ht : IsIrreducible t)
    (e : Representation.Equiv sph[μ] t) :
    ∃ (τ : FDRep ℂ K)
      (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ τ) τ.ρ)
      (hirr : IsIrreducible τ.ρ),
      compactTypeMk τ hτ hirr ∈ petiteCompactTypes A K Z δ ∧
        Nonempty (Representation.Equiv sph[τ.ρ] t) := by
  classical
  let : IsTopologicalGroup ↥K := topologicalGroup_of_lieGroup (I := I) (n := ∞)
  let : IsSemisimpleRepresentation μ := isSemisimpleRepresentation_of_smoothFinite hV μ hμ
  let : IsIrreducible t := ht
  obtain ⟨P, hP, hS, hτ, hlev, ⟨es⟩⟩ :=
    exists_smooth_bounded_sphericalMultiplicity_summand_of_pullback A K μ hV hμ Z 2 hlevel
      (MonoidHom.id Q) Function.surjective_id t e
  let := hS
  let τ := FDRep.of (Representation.ofModule (k := ℂ) (G := K) P)
  have eτ : Representation.Equiv sph[τ.ρ] t := es
  have hsτ : IsSmoothFiniteRepresentation (I := I)
      (inferInstance : Module.Finite ℂ τ) τ.ρ := hτ
  have hirr : IsIrreducible τ.ρ := hP
  let : Nontrivial F := IsSimpleModule.nontrivial ℂ[Q] t.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  let f : CompactMultiplicity A K δ τ.ρ := eτ.symm x
  have hf : f ≠ 0 := fun h ↦ hx (eτ.symm.injective (h.trans eτ.symm.map_zero.symm))
  let : Fintype ↥M := Fintype.ofFinite _
  obtain ⟨j, hj⟩ := exists_trivial_intertwiner_of_invariant_functional ↥M _ f hf
  refine ⟨τ, hsτ, hirr, ?_, ⟨eτ⟩⟩
  apply (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ τ hsτ hirr).mpr
  exact ⟨(hasCompactTypeLevelAtMost_mk Z 2 τ hsτ hirr).mpr hlev, j, hj⟩

variable [Module.Finite ℂ F]

/-- The preceding realization gives membership in the original spherical
petite Weyl constituent set.

Blueprint: unitary_shimura.spherical_petite_realization
-/
theorem weylTypeMk_mem_sphericalPetiteWeylConstituents_of_level
    (μ : Representation ℂ K V) (hV : Module.Finite ℂ V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (Z : ι → GroupLieAlgebra I K) (hlevel : HasRepresentationLevelAtMost hV μ hμ Z 2)
    (t : Representation ℂ Q F) (ht : IsIrreducible t)
    (e : Representation.Equiv sph[μ] t) :
    weylTypeMk A K (FDRep.of t) ht ∈
      petiteWeylConstituents A K Z δ (trivial_comp_cartan_inclusion A K) := by
  obtain ⟨τ, hτ, hi, hpetite, ⟨eτ⟩⟩ :=
    exists_petiteCompactType_of_irreducible_sphericalMultiplicity A K μ hV hμ Z hlevel t ht e
  exact (weylTypeMk_mem_petiteWeylConstituents_iff A K Z δ
    (trivial_comp_cartan_inclusion A K) (FDRep.of t) ht).mpr
    ⟨τ, hτ, hi, hpetite, eτ.symm.toIntertwiningMap, eτ.symm.injective⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- An irreducible Weyl class embedded in the spherical multiplicity of a
smooth level-two compact representation belongs to the spherical petite
constituent set.

Blueprint: unitary_shimura.spherical_petite_realization
-/
theorem weylTypeMk_mem_sphericalPetiteWeylConstituents_of_embedding
    (μ : Representation ℂ K V) (hV : Module.Finite ℂ V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (Z : ι → GroupLieAlgebra I K) (hlevel : HasRepresentationLevelAtMost hV μ hμ Z 2)
    (t : Representation ℂ Q F) (ht : IsIrreducible t)
    (j : IntertwiningMap t sph[μ]) (hj : Function.Injective j) :
    weylTypeMk A K (FDRep.of t) ht ∈
      petiteWeylConstituents A K Z δ (trivial_comp_cartan_inclusion A K) := by
  classical
  let : IsTopologicalGroup ↥K := topologicalGroup_of_lieGroup (I := I) (n := ∞)
  let : IsSemisimpleRepresentation μ := isSemisimpleRepresentation_of_smoothFinite hV μ hμ
  let : IsIrreducible t := ht
  obtain ⟨P, hP, i, hi, k, hk⟩ :=
    exists_irreducible_compact_summand_of_spherical_embedding A K t j hj
  let τ := Representation.ofModule (k := ℂ) (G := K) P
  let hτ : Module.Finite ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ ↥K) (↥P)) :=
    letI := hV
    Module.Finite.of_injective i.toLinearMap hi
  have hsτ := isSmoothFiniteRepresentation_of_injective_intertwining hV hτ μ τ hμ
    i.toLinearMap hi (i.isIntertwining τ μ)
  have hlev := hlevel.of_injective_intertwining i hi (hW := hτ) (hτ := hsτ)
  let T := FDRep.of τ
  have hsT : IsSmoothFiniteRepresentation (I := I)
      (inferInstance : Module.Finite ℂ T) T.ρ := hsτ
  let : Nontrivial F := IsSimpleModule.nontrivial ℂ[Q] t.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  have hf : k x ≠ 0 := fun h ↦ hx (hk (h.trans k.map_zero.symm))
  let : Fintype ↥M := Fintype.ofFinite _
  obtain ⟨l, hl⟩ := exists_trivial_intertwiner_of_invariant_functional ↥M _ (k x) hf
  have hpet : compactTypeMk T hsT hP ∈ petiteCompactTypes A K Z δ :=
    (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ T hsT hP).mpr
      ⟨(hasCompactTypeLevelAtMost_mk Z 2 T hsT hP).mpr hlev, l, hl⟩
  exact (weylTypeMk_mem_petiteWeylConstituents_iff A K Z δ
    (trivial_comp_cartan_inclusion A K) (FDRep.of t) ht).mpr
    ⟨T, hsT, hP, hpet, k, hk⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- An irreducible constituent of the spherical multiplicity for a normalizer
quotient occurs in a smooth irreducible compact summand with the same level bound.

Blueprint: unitary_shimura.spherical_petite_realization
-/
theorem exists_smooth_bounded_summand_of_normalizerSphericalEmbedding
    {E' H' K' η : Type*} {X Y : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'}
    [Group K'] [TopologicalSpace K'] [ChartedSpace H' K']
    [LieGroup I' ∞ K'] [CompactSpace K'] [T2Space K']
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (L : Subgroup K') (M' : Subgroup L) [M'.Normal]
    (ρ : Representation ℂ K' X) (hX : Module.Finite ℂ X)
    (hρ : IsSmoothFiniteRepresentation (I := I') hX ρ)
    (Z : η → GroupLieAlgebra I' K') (c : ℝ)
    (hlevel : HasRepresentationLevelAtMost hX ρ hρ Z c)
    (t : Representation ℂ (L ⧸ M') Y) (ht : IsIrreducible t)
    (j : IntertwiningMap t
      (normalizerMultiplicityRepresentation M' (ρ.comp L.subtype) (Representation.trivial ℂ L ℂ)))
    (hj : Function.Injective j) :
    ∃ (τ : FDRep ℂ K')
      (hτ : IsSmoothFiniteRepresentation (I := I') (inferInstance : Module.Finite ℂ τ) τ.ρ),
      IsIrreducible τ.ρ ∧
      HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ τ) τ.ρ hτ Z c ∧
      ∃ j' : IntertwiningMap t (normalizerMultiplicityRepresentation M'
        (τ.ρ.comp L.subtype) (Representation.trivial ℂ L ℂ)), Function.Injective j' := by
  let : IsTopologicalGroup K' := topologicalGroup_of_lieGroup (I := I') (n := ∞)
  let : IsSemisimpleRepresentation ρ := isSemisimpleRepresentation_of_smoothFinite hX ρ hρ
  let : IsIrreducible t := ht
  obtain ⟨S, hS, i, hi, j', hj'⟩ :=
    exists_irreducible_summand_of_normalizerSphericalEmbedding L M' ρ t j hj
  let σ := Representation.ofModule (k := ℂ) (G := K') S
  let hSfinite : Module.Finite ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ K') S) :=
    letI := hX
    Module.Finite.of_injective i.toLinearMap hi
  let hσ := isSmoothFiniteRepresentation_of_injective_intertwining hX hSfinite ρ σ hρ
    i.toLinearMap hi (i.isIntertwining σ ρ)
  have hb := hlevel.of_injective_intertwining i hi (hW := hSfinite) (hτ := hσ)
  let τ := FDRep.of σ
  exact ⟨τ, hσ, hS, hb, j', hj'⟩

end Langlands.RealCoveringGroups
