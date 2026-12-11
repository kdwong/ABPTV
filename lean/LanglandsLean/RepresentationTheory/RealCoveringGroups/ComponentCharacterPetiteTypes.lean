import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages

/-!
# Component characters and petite Weyl constituents

Home node: `unitary_shimura.petite_type_sets`.

If a character of the compact group is trivial on an open subgroup, tensoring
with it leaves the differential unchanged. Tensoring both arguments of the
compact multiplicity space with this character preserves the normalizer action.
-/

noncomputable section

open Representation Topology
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {K V F : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup F] [Module ℂ F]

theorem scalarCharacterTwist_inv_cancel (χ : K →* ℂˣ) (ρ : Representation ℂ K V) :
    scalarCharacterTwist χ⁻¹ (scalarCharacterTwist χ ρ) = ρ := by
  ext k v
  change (↑((χ k)⁻¹) : ℂ) • ((χ k : ℂ) • ρ k v) = ρ k v
  rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem scalarCharacterTwist_irreducible (χ : K →* ℂˣ) (ρ : Representation ℂ K V)
    (hρ : IsIrreducible ρ) : IsIrreducible (scalarCharacterTwist χ ρ) := by
  let := hρ
  let e : Subrepresentation (scalarCharacterTwist χ ρ) ≃o Subrepresentation ρ := {
    toFun := fun S ↦ ⟨S.toSubmodule, fun k v hv ↦ by
      have h := S.toSubmodule.smul_mem (↑((χ k)⁻¹) : ℂ) (S.apply_mem_toSubmodule k hv)
      change (↑((χ k)⁻¹) : ℂ) • ((χ k : ℂ) • ρ k v) ∈ S.toSubmodule at h
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h⟩
    invFun := fun S ↦ ⟨S.toSubmodule, fun k v hv ↦
      S.toSubmodule.smul_mem (χ k : ℂ) (S.apply_mem_toSubmodule k hv)⟩
    left_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
    right_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
    map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.mpr inferInstance

private theorem twist_intertwines (χ : K →* ℂˣ)
    (ρ : Representation ℂ K V) (τ : Representation ℂ K F) (f : V →ₗ[ℂ] F) :
    (∀ k, f.comp (scalarCharacterTwist χ ρ k) = (scalarCharacterTwist χ τ k).comp f) ↔
      ∀ k, f.comp (ρ k) = (τ k).comp f := by
  constructor
  · intro hf k
    ext v
    have h := LinearMap.congr_fun (hf k) v
    change f ((χ k : ℂ) • ρ k v) = (χ k : ℂ) • τ k (f v) at h
    rw [map_smul] at h
    exact (smul_right_injective F (Units.ne_zero (χ k))) h
  · intro hf k
    ext v
    change f ((χ k : ℂ) • ρ k v) = (χ k : ℂ) • τ k (f v)
    rw [map_smul]
    exact congrArg ((χ k : ℂ) • ·) (LinearMap.congr_fun (hf k) v)

private def twistHomEquiv (χ : K →* ℂˣ)
    (ρ : Representation ℂ K V) (τ : Representation ℂ K F) :
    IntertwiningMap ρ τ ≃ₗ[ℂ]
      IntertwiningMap (scalarCharacterTwist χ ρ) (scalarCharacterTwist χ τ) where
  toFun f := ⟨f.toLinearMap, (twist_intertwines χ ρ τ _).mpr f.isIntertwining'⟩
  invFun f := ⟨f.toLinearMap, (twist_intertwines χ ρ τ _).mp f.isIntertwining'⟩
  left_inv f := by ext v; rfl
  right_inv f := by ext v; rfl
  map_add' f g := by ext v; rfl
  map_smul' a f := by ext v; rfl

section Smooth

variable {E H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K] [hLie : LieGroup I ∞ K]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]
  (χ : K →* ℂˣ) (hχ : IsOpen (χ.ker : Set K))
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
  (hs : IsSmoothFiniteRepresentation (I := I) hV ρ)

include hLie hχ in
private theorem character_eventually_eq (k : K) : ∀ᶠ l in 𝓝 k, χ l = χ k := by
  let : ContinuousMul K := continuousMul_of_contMDiffMul I ∞
  have h : ∀ᶠ l in 𝓝 k, k⁻¹ * l ∈ χ.ker := by
    apply (hχ.preimage (continuous_const.mul continuous_id)).mem_nhds
    change k⁻¹ * k ∈ χ.ker
    simp
  filter_upwards [h] with l hl
  have hkl : χ (k⁻¹ * l) = 1 := hl
  rw [map_mul, map_inv, inv_mul_eq_one] at hkl
  exact hkl.symm

include hχ hs in
private theorem smooth_twist :
    IsSmoothFiniteRepresentation (I := I) hV (scalarCharacterTwist χ ρ) := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  have h := (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hs
  apply (isSmoothFiniteRepresentation_iff_contMDiff hV _ e).mpr
  intro v k
  apply (h ((χ k : ℂ) • v) k).congr_of_eventuallyEq
  filter_upwards [character_eventually_eq (I := I) χ hχ k] with l hl
  change e ((χ l : ℂ) • ρ l v) = e (ρ l ((χ k : ℂ) • v))
  rw [map_smul (ρ l), hl]

include hχ in
private theorem level_twist (Z : ι → GroupLieAlgebra I K) (c : ℝ)
    (ht : IsSmoothFiniteRepresentation (I := I) hV (scalarCharacterTwist χ ρ)) :
    HasRepresentationLevelAtMost hV (scalarCharacterTwist χ ρ) ht Z c ↔
      HasRepresentationLevelAtMost hV ρ hs Z c := by
  have hd (X : GroupLieAlgebra I K) :
      imaginaryFiniteRepresentationDifferential hV (scalarCharacterTwist χ ρ) ht X =
        imaginaryFiniteRepresentationDifferential hV ρ hs X := by
    ext v
    simp only [imaginaryFiniteRepresentationDifferential_apply]
    congr 1
    let := hV
    let e := (Module.finBasis ℂ V).equivFun
    apply e.injective
    rw [finiteOrbitDerivative_map hV _ e ht, finiteOrbitDerivative_map hV _ e hs]
    congr 1
    apply Filter.EventuallyEq.mfderiv_eq
    filter_upwards [character_eventually_eq (I := I) χ hχ (1 : K)] with k hk
    change e ((χ k : ℂ) • ρ k v) = e (ρ k v)
    simp [hk]
  unfold HasRepresentationLevelAtMost
  simp only [hd]

end Smooth

section Multiplicity

variable {G : Type*} [Group G] (A K : Subgroup G)

private abbrev cartanInclusion : ↥(A ⊓ K) →* ↥K :=
  Subgroup.inclusion inf_le_right

private abbrev normalizerInclusion : ↥(K ⊓ Subgroup.normalizer A) →* ↥K :=
  Subgroup.inclusion inf_le_left

variable (χ : K →* ℂˣ) {δ : Representation ℂ ↥(A ⊓ K) F}
  {μ₀ : Representation ℂ K F} {μ : Representation ℂ K V}
  (hδ : μ₀.comp (cartanInclusion A K) = δ)

/-- Tensoring both arguments with the same character preserves the Weyl action
on the compact multiplicity space. The equivalence sends each map to the same
underlying linear map.

Blueprint: unitary_shimura.petite_type_sets
-/
def compactMultiplicityRepresentationEquivCharacterTwist
    (hδt : (scalarCharacterTwist χ μ₀).comp (cartanInclusion A K) =
      scalarCharacterTwist (χ.comp (cartanInclusion A K)) δ) :
    (compactMultiplicityRepresentation (μ := μ) hδ).Equiv
      (compactMultiplicityRepresentation (μ := scalarCharacterTwist χ μ) hδt) := by
  let iM := cartanInclusion A K
  let iN := normalizerInclusion A K
  let L : CompactMultiplicity A K δ μ ≃ₗ[ℂ]
      CompactMultiplicity A K (scalarCharacterTwist (χ.comp iM) δ)
        (scalarCharacterTwist χ μ) :=
    twistHomEquiv (χ.comp iM) (μ.comp iM) δ
  refine Representation.Equiv.mk L ?_
  intro w
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  ext f v
  change (compactMultiplicityRepresentation (μ := μ) hδ (QuotientGroup.mk n) f) v =
    (compactMultiplicityRepresentation (μ := scalarCharacterTwist χ μ)
      hδt (QuotientGroup.mk n) (L f)) v
  rw [compactMultiplicityRepresentation_apply, compactMultiplicityRepresentation_apply]
  change μ₀ (iN n) (f (μ (iN n⁻¹) v)) =
    (χ (iN n) : ℂ) • μ₀ (iN n) (f ((χ (iN n⁻¹) : ℂ) • μ (iN n⁻¹) v))
  have hc : χ (iN n) * χ (iN n⁻¹) = 1 := by simp
  simp only [map_smul, smul_smul, ← Units.val_mul, hc, Units.val_one, one_smul]

variable {E H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace ↥K] [ChartedSpace H ↥K] [LieGroup I ∞ ↥K] [CompactSpace ↥K]

private local instance componentPetiteRealModule (τ : FDRep ℂ K) : Module ℝ τ := Module.restrictScalars ℝ ℂ τ
private local instance componentPetiteScalarTower (τ : FDRep ℂ K) : IsScalarTower ℝ ℂ τ :=
  IsScalarTower.restrictScalars ℝ ℂ τ

local notation "iM[" A "," K "]" => cartanInclusion A K

private theorem petiteWeylConstituents_subset_characterTwist
    (hχ : IsOpen (χ.ker : Set K)) (Z : ι → GroupLieAlgebra I K)
    (hδt : (scalarCharacterTwist χ μ₀).comp iM[A,K] = scalarCharacterTwist (χ.comp iM[A,K]) δ) :
    petiteWeylConstituents A K Z δ hδ ⊆
      petiteWeylConstituents A K Z (scalarCharacterTwist (χ.comp iM[A,K]) δ) hδt := by
  rintro s ⟨τ, hs, hi, hτ, σ, hσ, hclass, f, hf⟩
  obtain ⟨hlevel, j, hj⟩ :=
    (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ τ hs hi).mp hτ
  let τt := FDRep.of (scalarCharacterTwist χ τ.ρ)
  have hst : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ τt) τt.ρ :=
    smooth_twist χ hχ _ τ.ρ hs
  have hit : IsIrreducible τt.ρ := scalarCharacterTwist_irreducible χ τ.ρ hi
  have hlevelt : HasCompactTypeLevelAtMost Z 2 (compactTypeMk τt hst hit) :=
    (level_twist χ hχ _ τ.ρ hs Z 2 hst).mpr hlevel
  have hjt : compactTypeMk τt hst hit ∈
      petiteCompactTypes A K Z (scalarCharacterTwist (χ.comp iM[A,K]) δ) :=
    (compactTypeMk_mem_petiteCompactTypes_iff A K Z _ τt hst hit).mpr
      ⟨hlevelt, twistHomEquiv (χ.comp iM[A,K]) δ (τ.ρ.comp iM[A,K]) j, hj⟩
  let e := compactMultiplicityRepresentationEquivCharacterTwist A K χ (μ := τ.ρ) hδ hδt
  exact ⟨τt, hst, hit, hjt, σ, hσ, hclass, e.toIntertwiningMap.comp f, e.injective.comp hf⟩

/-- The set of Weyl constituents of petite compact types is invariant under
twisting the inducing representation and its compact extension by a character
trivial on an open subgroup.

Blueprint: unitary_shimura.petite_type_sets
-/
theorem petiteWeylConstituents_eq_characterTwist
    (hχ : IsOpen (χ.ker : Set K)) (Z : ι → GroupLieAlgebra I K)
    (hδt : (scalarCharacterTwist χ μ₀).comp iM[A,K] = scalarCharacterTwist (χ.comp iM[A,K]) δ) :
    petiteWeylConstituents A K Z (scalarCharacterTwist (χ.comp iM[A,K]) δ) hδt =
      petiteWeylConstituents A K Z δ hδ := by
  apply Set.Subset.antisymm _ (petiteWeylConstituents_subset_characterTwist A K χ hδ hχ Z hδt)
  have ho : IsOpen ((χ⁻¹).ker : Set K) := by
    convert hχ using 1
    ext k
    simp
  have he : (χ⁻¹).comp iM[A,K] = (χ.comp iM[A,K])⁻¹ := rfl
  have he₁ := scalarCharacterTwist_inv_cancel χ μ₀
  have he₂ : scalarCharacterTwist ((χ⁻¹).comp iM[A,K])
      (scalarCharacterTwist (χ.comp iM[A,K]) δ) = δ := by
    rw [he, scalarCharacterTwist_inv_cancel]
  have hh : (scalarCharacterTwist χ⁻¹ (scalarCharacterTwist χ μ₀)).comp iM[A,K] =
      scalarCharacterTwist ((χ⁻¹).comp iM[A,K]) (scalarCharacterTwist (χ.comp iM[A,K]) δ) := by
    rw [he₁, he₂, hδ]
  have h := petiteWeylConstituents_subset_characterTwist A K χ⁻¹ hδt ho Z hh
  convert h using 1
  congr <;> first | exact he₁.symm | exact he₂.symm

set_option maxHeartbeats 800000 in
/-- The linear pseudospherical constituent set equals the spherical constituent
set whenever the compact extension is given by a component character.

Blueprint: unitary_shimura.petite_type_sets
-/
theorem petiteWeylConstituents_eq_spherical_of_openKernel
    (hχ : IsOpen (χ.ker : Set K)) (Z : ι → GroupLieAlgebra I K) :
    petiteWeylConstituents A K Z
        (scalarCharacterTwist (χ.comp iM[A,K]) (1 : Representation ℂ ↥(A ⊓ K) ℂ))
        (show (scalarCharacterTwist χ (1 : Representation ℂ K ℂ)).comp iM[A,K] =
          scalarCharacterTwist (χ.comp iM[A,K]) (1 : Representation ℂ ↥(A ⊓ K) ℂ) from rfl) =
      petiteWeylConstituents A K Z (1 : Representation ℂ ↥(A ⊓ K) ℂ)
        (show (1 : Representation ℂ K ℂ).comp iM[A,K] = 1 from rfl) :=
  petiteWeylConstituents_eq_characterTwist A K χ
    (δ := (1 : Representation ℂ ↥(A ⊓ K) ℂ))
    (μ₀ := (1 : Representation ℂ K ℂ)) rfl hχ Z rfl

set_option backward.isDefEq.respectTransparency false in
/-- Twisting an individual petite compact type by the inverse of its
inducing character gives a spherical petite type with equivalent Weyl
multiplicity when the character has open kernel.

Blueprint: unitary_shimura.petite_type_sets
-/
theorem exists_sphericalPetiteCompact_equiv_of_openKernel
    (hχ : IsOpen (χ.ker : Set K)) (Z : ι → GroupLieAlgebra I K)
    (τ : FDRep ℂ K)
    (hs : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ τ) τ.ρ)
    (hi : IsIrreducible τ.ρ)
    (hτ : compactTypeMk τ hs hi ∈ petiteCompactTypes A K Z
      (scalarCharacterTwist (χ.comp iM[A,K]) (1 : Representation ℂ ↥(A ⊓ K) ℂ))) :
    ∃ (υ : FDRep ℂ K)
      (ht : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ υ) υ.ρ)
      (hj : IsIrreducible υ.ρ),
      compactTypeMk υ ht hj ∈ petiteCompactTypes A K Z
        (1 : Representation ℂ ↥(A ⊓ K) ℂ) ∧
      Nonempty (Representation.Equiv
        (compactMultiplicityRepresentation (μ := τ.ρ)
          (show (scalarCharacterTwist χ (1 : Representation ℂ K ℂ)).comp iM[A,K] =
            scalarCharacterTwist (χ.comp iM[A,K]) (1 : Representation ℂ ↥(A ⊓ K) ℂ) from rfl))
        (compactMultiplicityRepresentation (μ := υ.ρ)
          (show (1 : Representation ℂ K ℂ).comp iM[A,K] = 1 from rfl))) := by
  let μ₀ := scalarCharacterTwist χ (1 : Representation ℂ K ℂ)
  let δ := scalarCharacterTwist (χ.comp iM[A,K]) (1 : Representation ℂ ↥(A ⊓ K) ℂ)
  obtain ⟨hl, f, hf⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ τ hs hi).mp hτ
  have ho : IsOpen ((χ⁻¹).ker : Set K) := by
    convert hχ using 1
    ext k
    simp
  let υ := FDRep.of (scalarCharacterTwist χ⁻¹ τ.ρ)
  have ht : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ υ) υ.ρ :=
    smooth_twist χ⁻¹ ho _ τ.ρ hs
  have hj : IsIrreducible υ.ρ := scalarCharacterTwist_irreducible χ⁻¹ τ.ρ hi
  have hlevel : HasCompactTypeLevelAtMost Z 2 (compactTypeMk υ ht hj) :=
    (level_twist χ⁻¹ ho _ τ.ρ hs Z 2 ht).mpr hl
  have he : (χ⁻¹).comp iM[A,K] = (χ.comp iM[A,K])⁻¹ := rfl
  have hμ₀ : scalarCharacterTwist χ⁻¹ μ₀ = 1 := scalarCharacterTwist_inv_cancel χ _
  have hδ : scalarCharacterTwist ((χ⁻¹).comp iM[A,K]) δ = 1 := by
    rw [he]
    exact scalarCharacterTwist_inv_cancel (χ.comp iM[A,K]) _
  have hδt : (scalarCharacterTwist χ⁻¹ μ₀).comp iM[A,K] =
      scalarCharacterTwist ((χ⁻¹).comp iM[A,K]) δ := by
    rw [hμ₀, hδ]
    rfl
  let g := twistHomEquiv ((χ⁻¹).comp iM[A,K]) δ (τ.ρ.comp iM[A,K]) f
  let e := compactMultiplicityRepresentationEquivCharacterTwist A K χ⁻¹
    (μ₀ := μ₀) (μ := τ.ρ) (δ := δ) rfl hδt
  refine ⟨υ, ht, hj, (compactTypeMk_mem_petiteCompactTypes_iff A K Z _ υ ht hj).mpr
    ⟨hlevel, ?_⟩, ?_⟩
  · refine ⟨⟨g.toLinearMap, ?_⟩, hf⟩
    intro m
    have hm := DFunLike.congr_fun hδ m
    have h := g.isIntertwining' m
    rw [hm] at h
    exact h
  · have transport (ν : Representation ℂ K ℂ) (ε : Representation ℂ ↥(A ⊓ K) ℂ)
        (hνε : ν.comp iM[A,K] = ε) (hn : ν = 1) (hε : ε = 1) :
        Representation.Equiv (compactMultiplicityRepresentation (μ := υ.ρ) hνε)
          (compactMultiplicityRepresentation (μ := υ.ρ)
            (show (1 : Representation ℂ K ℂ).comp iM[A,K] = 1 from rfl)) := by
      subst ν
      subst ε
      exact Representation.Equiv.refl _
    exact ⟨e.trans (transport _ _ hδt hμ₀ hδ)⟩

end Multiplicity

section AmbientComponents

variable {G E H ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyConnectedSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (A K : Subgroup G) [ChartedSpace H ↥K] [LieGroup I ∞ ↥K] [CompactSpace ↥K]

set_option maxHeartbeats 800000 in
/-- A compact character trivial on the intersection with the ambient identity
component gives the same petite Weyl constituents as the trivial character.

Blueprint: unitary_shimura.petite_type_sets
-/
theorem petiteWeylConstituents_eq_spherical_of_componentCharacter
    (χ : K →* ℂˣ) (hχ : ∀ k : K, (k : G) ∈ connectedComponent (1 : G) → χ k = 1)
    (Z : ι → GroupLieAlgebra I K) :
    petiteWeylConstituents A K Z
        (scalarCharacterTwist (χ.comp (cartanInclusion A K))
          (1 : Representation ℂ ↥(A ⊓ K) ℂ))
        (show (scalarCharacterTwist χ (1 : Representation ℂ K ℂ)).comp
          (cartanInclusion A K) = _ from rfl) =
      petiteWeylConstituents A K Z (1 : Representation ℂ ↥(A ⊓ K) ℂ)
        (show (1 : Representation ℂ K ℂ).comp (cartanInclusion A K) = 1 from rfl) := by
  apply petiteWeylConstituents_eq_spherical_of_openKernel A K χ _ Z
  let L := (Subgroup.connectedComponentOfOne G).comap K.subtype
  have hL : L ≤ χ.ker := fun k hk ↦ hχ k hk
  exact Subgroup.isOpen_mono hL (isOpen_connectedComponent.preimage continuous_subtype_val)

end AmbientComponents

end Langlands.RealCoveringGroups
