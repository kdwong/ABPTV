import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalTypeANormalizerProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPrescribedExteriorCompactTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductRotationLevel

/-! # The single-factor rows of ABPTV Table 4 -/

noncomputable section

open Matrix Module Representation Set
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

local instance (priority := 25) typeDSingleFactorModuleReal {X : Type*} [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
local instance (priority := 25) typeDSingleFactorScalarTower {X : Type*} [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 25000

section Orthogonal

variable {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]

local notation "O" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "K" => (O × O)
local notation "S" => (LieAlgebra.Orthogonal.so J ℝ).toSubmodule
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "Iₖ" => (ModelWithCorners.prod Iₛ Iₛ)
local notation "N" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
set_option quotPrecheck false in
local notation "M" => (typeD_splitWeylAction (J := J)).ker
set_option quotPrecheck false in
local notation "W" => (↥N ⧸ M)
local notation "D" => (evenSignedPermutation (ι := J))
set_option quotPrecheck false in
local notation "qD" => (typeD_splitWeylEquiv (J := J)).toMonoidHom
local notation "sph[" τ "]" => normalizerMultiplicityRepresentation M
  ((τ).comp (N).subtype) (Representation.trivial ℂ (N : Type) ℂ)

local notation "permD" => SemidirectProduct.rightHom.comp ((D).subtype.comp qD)
local notation "Aₐ" => specialLinearDiagonalCartan J
local notation "Nₐ" => (specialLinearOrthogonalSubgroup J ⊓
  Subgroup.normalizer (Aₐ : Set (Matrix.SpecialLinearGroup J ℝ)))
local notation "Mₐ" => (Aₐ).subgroupOf Nₐ
local notation "sphA[" ρ "]" => normalizerMultiplicityRepresentation Mₐ
  ((ρ).comp (typeACompactNormalizerToOrthogonal (ι := J))) (Representation.trivial ℂ ↥Nₐ ℂ)

private def typeD_snd_to_fst_spherical {X : Type*} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ O X) :
    Representation.Equiv (sph[ρ.comp (MonoidHom.snd O O)])
      (sph[ρ.comp (MonoidHom.fst O O)]) := by
  let f := typeD_splitNormalizer_exchange (J := J)
  have hf (g : N) : typeD_splitWeylAction (f g) = typeD_splitWeylAction g :=
    Subtype.ext (typeD_splitWeylAction_exchange g)
  have hk : (M).map f.toMonoidHom = M := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      change typeD_splitWeylAction (f x) = 1
      rwa [hf]
    · intro hg
      refine ⟨f.symm g, ?_, f.apply_symm_apply g⟩
      change typeD_splitWeylAction (f.symm g) = 1
      rw [← hf, f.apply_symm_apply]
      exact hg
  let q := QuotientGroup.map M M f.toMonoidHom
    ((Subgroup.map_le_iff_le_comap).mp (le_of_eq hk))
  have hq : q = MonoidHom.id W := by
    apply MonoidHom.ext
    intro w
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    apply (typeD_splitWeylEquiv (J := J)).injective
    exact hf g
  have E := normalizerSphericalMultiplicityEquiv_comp_of_map_eq M M f.toMonoidHom hk
    ((ρ.comp (MonoidHom.snd O O)).comp (N).subtype)
  change Representation.Equiv ((sph[ρ.comp (MonoidHom.snd O O)]).comp q)
    sph[ρ.comp (MonoidHom.fst O O)] at E
  simpa only [hq, MonoidHom.comp_id] using E

set_option maxHeartbeats 1500000 in
private def typeD_single_factor_spherical {X : Type*} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ O X) (k : ℕ)
    (E : Representation.Equiv
      sphA[ρ]
      ((twoRowDeletionKernel (ι := J) k).toRepresentation.comp
        (typeACompactWeylEquiv (ι := J)).toMonoidHom)) :
    Representation.Equiv sph[ρ.comp (MonoidHom.snd O O)]
      ((twoRowDeletionKernel (ι := J) k).toRepresentation.comp permD) := by
  let s := Equiv.sumEmpty J (PEmpty : Type)
  let e := Function.Embedding.refl J
  let p := orthogonalProductTypeANormalizerProjection e
  have hM : (M).map p = Mₐ := by
    rw [typeD_splitWeylAction_ker_eq_splitAction]
    exact orthogonalProductTypeANormalizerProjection_map_kernel s
  let q := QuotientGroup.map M Mₐ p ((Subgroup.map_le_iff_le_comap).mp (le_of_eq hM))
  let r := typeACompactNormalizerToOrthogonal (ι := J)
  let π := (MonoidHom.snd O O).comp (N).subtype
  have hp : r.comp p = π := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    exact typeACompactNormalizerToOrthogonal_matrix (p g)
  have hρ : (ρ.comp r).comp p = (ρ.comp (MonoidHom.snd O O)).comp (N).subtype := by
    rw [MonoidHom.comp_assoc, hp, ← MonoidHom.comp_assoc]
  let F := normalizerSphericalMultiplicityEquiv_comp_of_map_eq M Mₐ p hM (ρ.comp r)
  let m := (sphA[ρ]).comp q
  have F' : Representation.Equiv m sph[ρ.comp (MonoidHom.snd O O)] := hρ ▸ F
  have hq (g : W) : typeACompactWeylEquiv (q g) = permD g := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact orthogonalProductTypeANormalizerProjection_permutation e g
  let t := (twoRowDeletionKernel (ι := J) k).toRepresentation
  let E' : Representation.Equiv m (t.comp permD) :=
    Representation.Equiv.mk E.toLinearEquiv (fun g ↦ by
      have h := E.isIntertwining' (q g)
      change E.toLinearMap.comp (m g) =
        (t (typeACompactWeylEquiv (q g))).comp E.toLinearMap at h
      rwa [hq g] at h)
  exact F'.symm.trans E'

end Orthogonal

section SingleFactor

variable {n : ℕ} {η : Type*}

local notation "J" => Fin (n+1)
local notation "O" => (Matrix.specialOrthogonalGroup J ℝ : Type)
local notation "K" => (O × O)
local notation "S" => (LieAlgebra.Orthogonal.so J ℝ).toSubmodule
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "Iₖ" => (ModelWithCorners.prod Iₛ Iₛ)
local notation "U" => Fin (Fintype.card J - 2)
local notation "N" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
set_option quotPrecheck false in
local notation "M" => (typeD_splitWeylAction («J» := J)).ker
set_option quotPrecheck false in
local notation "sph[" τ "]" => normalizerMultiplicityRepresentation M
  ((τ).comp (N).subtype) (Representation.trivial ℂ (N : Type) ℂ)
set_option quotPrecheck false in
local notation "specht[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
  (SemidirectProduct.rightHom.comp ((evenSignedPermutation (ι := J)).subtype.comp
    (typeD_splitWeylEquiv («J» := J)).toMonoidHom))
local notation "a" => typeAConsecutivePairIndex (n := n)
local notation "P" => Fin ((n+1)/2)
local notation "𝔨" => GroupLieAlgebra Iₛ O
local notation "E[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (E[k] ⊗[ℂ] E[k])
local notation "L[" k "," x "]" => compactExteriorTensorOrbitSpan k x

local instance typeDSingleFactorTensorAddGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance typeDSingleFactorOrbitAddGroup (k : ℕ) (x : V[k]) :
    AddCommGroup ↥(L[k,x]).toSubmodule := Submodule.addCommGroup (R := ℂ) («M» := V[k]) _

local instance typeDSingleFactorLieGroup : LieGroup Iₛ (minSmoothness ℝ 3) O :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- Both single-factor rows retain the highest-weight vector from the
special orthogonal exterior tensor construction. Their spherical
multiplicities are the same two-row Specht representation. -/
theorem exists_typeD_single_factor_petite (k : ℕ) (hk : k+1 ≤ (n+1)/2)
    (negativeLast : Bool) (hε : 2 * ((n+1)/2) + 1 = n+1 → negativeLast = false)
    (γ : η → ℝ → K) (hγ₀ : ∀ α, γ α 0 = 1)
    (hγ : ∀ α, ContMDiff 𝓘(ℝ, ℝ) Iₖ ∞ (γ α))
    (hPaired : ∀ α, ∃ (q : Fin 2 ⊕ U ≃ J) (d : ℝ), (d = 1 ∨ d = -1) ∧
      ((∀ t, γ α t = orthogonalPairedPlaneRotation q q d t) ∨
        (∀ t, γ α t = orthogonalPairedPlaneRotation q q d (-t)))) :
    let Z := fun α ↦ rootCompactGenerator (I := Iₖ) (γ α) (hγ₀ α)
    let d := k + 1
    ∃ (opp : J → J) (ho : Function.Involutive opp) (p : P ↪ J) (h : J → ℝ)
      (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (hsm : IsSmoothFiniteRepresentation (I := Iₛ) inferInstance
        (compactExteriorTensorRepresentation (ι := J) d))
      (q : Fin d × Bool ↪ J) (c : Fin d → ℂ)
      (e : P → (Fin 2 ⊕ U) ≃ J),
      (∀ i, opp (p i) = (a i).castSucc ∧ p i = (a i).succ) ∧
      (∀ x, h (opp x) = -h x) ∧ Function.Injective h ∧ StrictAnti (h ∘ p) ∧
      (∀ i, e i (.inl 0) = opp (p i) ∧ e i (.inl 1) = p i ∧
        φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
          (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
      let D := (complexifiedFiniteRepresentationLieHom (I := Iₛ) («K» := O)
        inferInstance (compactExteriorTensorRepresentation (ι := J) d) hsm).comp φ.symm.toLieHom
      (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) x =
        (typeAExteriorHighestWeight d negativeLast i : ℂ) • x) ∧
      (∀ i j, h j < h i → D (orthogonalPairingRootVector opp ho i j) x = 0) ∧
      ∀ π : K →* O, (π = MonoidHom.snd O O ∨ π = MonoidHom.fst O O) →
        let τ := (L[d,x]).toRepresentation.comp π
        ∃ hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ,
          Representation.IsIrreducible τ ∧ HasRepresentationLevelAtMost inferInstance τ hτ Z 2 ∧
          Nontrivial (NormalizerMultiplicity M (τ.comp (N).subtype)
            (Representation.trivial ℂ ↥N ℂ)) ∧
          Nonempty (Representation.Equiv sph[τ] specht[k]) := by
  classical
  intro Z d
  obtain ⟨opp, ho, p, h, φ, hsm, q, c, e, hc, hp, hh, hinj, hanti, he, hi, hw, hr,
    ⟨hL, hs, hl⟩, _, _⟩ :=
    exists_typeA_prescribedExteriorCompactType (n := n) k hk negativeLast hε
  let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
  let σ := (L[d,x]).toRepresentation
  let : Module.Finite ℂ ↥(L[d,x]).toSubmodule := hL
  have hk' : 2 * (k+1) ≤ Fintype.card J := by rw [Fintype.card_fin]; omega
  let E := typeAExteriorTensorOrbitNormalizerSphericalEquiv k q c hc hk'
  let F := typeD_single_factor_spherical σ k E
  let S₂ := (twoRowDeletionKernel (ι := J) k).toRepresentation
  let : IsIrreducible S₂ := twoRowDeletionKernel_irreducible hk'
  let : Nontrivial ↥(twoRowDeletionKernel (ι := J) k).toSubmodule :=
    IsSimpleModule.nontrivial ℂ[Equiv.Perm J] S₂.asModule
  choose φ₀ u hu hrot using hPaired
  refine ⟨opp, ho, p, h, φ, hsm, q, c, e, hp, hh, hinj, hanti, he, hw, hr, ?_⟩
  rintro π (rfl | rfl)
  · let π := MonoidHom.snd O O
    have hpπ : Function.Surjective π := fun g ↦ ⟨(1,g), rfl⟩
    have hsπ : ContMDiff Iₖ Iₛ ∞ π := contMDiff_snd
    have hγπ (i : η) : (∀ t, π (γ i t) = typeACompactPlaneRotation (φ₀ i) t) ∨
        (∀ t, π (γ i t) = typeACompactPlaneRotation (φ₀ i) (-t)) := by
      rcases hu i with hd | hd <;> rcases hrot i with h | h
      · exact Or.inl (fun t ↦ by rw [h, orthogonalPairedPlaneRotation, hd, one_mul]; rfl)
      · exact Or.inr (fun t ↦ by rw [h, orthogonalPairedPlaneRotation, hd, one_mul]; rfl)
      · exact Or.inr (fun t ↦ by rw [h, orthogonalPairedPlaneRotation, hd, neg_one_mul]; rfl)
      · exact Or.inl (fun t ↦ by rw [h, orthogonalPairedPlaneRotation, hd, neg_one_mul, neg_neg]; rfl)
    exact ⟨hs.comp π hsπ, (irreducible_comp_surjective_iff π hpπ σ).mpr hi,
      hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations hL σ hs π hsπ φ₀
        typeACompactPlaneRotation γ contMDiff_typeACompactPlaneRotation_cayley hγ
        typeACompactPlaneRotation_zero hγ₀ hγπ 2 ⟨by norm_num, fun p ↦ (hl p).2 ()⟩,
      F.symm.injective.nontrivial, ⟨F⟩⟩
  · let π := MonoidHom.fst O O
    have hpπ : Function.Surjective π := fun g ↦ ⟨(g,1), rfl⟩
    have hsπ : ContMDiff Iₖ Iₛ ∞ π := contMDiff_fst
    have hγπ (i : η) : (∀ t, π (γ i t) = typeACompactPlaneRotation (φ₀ i) t) ∨
        (∀ t, π (γ i t) = typeACompactPlaneRotation (φ₀ i) (-t)) := by
      rcases hrot i with h | h
      · exact Or.inl (fun t ↦ congrArg Prod.fst (h t))
      · exact Or.inr (fun t ↦ congrArg Prod.fst (h t))
    exact ⟨hs.comp π hsπ, (irreducible_comp_surjective_iff π hpπ σ).mpr hi,
      hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations hL σ hs π hsπ φ₀
        typeACompactPlaneRotation γ contMDiff_typeACompactPlaneRotation_cayley hγ
        typeACompactPlaneRotation_zero hγ₀ hγπ 2 ⟨by norm_num, fun p ↦ (hl p).2 ()⟩,
      (F.symm.trans (typeD_snd_to_fst_spherical σ)).injective.nontrivial,
      ⟨(typeD_snd_to_fst_spherical σ).symm.trans F⟩⟩

end SingleFactor


end Langlands.RealCoveringGroups
