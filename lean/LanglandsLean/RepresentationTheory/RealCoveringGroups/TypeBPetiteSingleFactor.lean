import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalTypeANormalizerProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPrescribedExteriorCompactTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalNegativeFactorLevel

/-! # The single-factor row of the spherical petite table in odd orthogonal signature -/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley Matrix.Norms.Operator

variable {n : ℕ} {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

set_option quotPrecheck false

local notation "Jᵦ" => Fin (n+1)
local notation "Iᵦ" => Unit ⊕ Jᵦ
local notation "O[" L "]" => (Matrix.specialOrthogonalGroup L ℝ : Type _)
local notation "K" => (O[Iᵦ] × O[Jᵦ])
local notation "π" => MonoidHom.snd O[Iᵦ] O[Jᵦ]
local notation "e" => (Function.Embedding.inr : Jᵦ ↪ Iᵦ)
local notation "𝔬[" L "]" => ↥(LieAlgebra.Orthogonal.so L ℝ).toSubmodule
local notation "Iₛ" => 𝓘(ℝ, 𝔬[Jᵦ])
local notation "Iₖ" => ModelWithCorners.prod 𝓘(ℝ, 𝔬[Iᵦ]) Iₛ
local notation "N" => orthogonalProductSplitNormalizer e
set_option quotPrecheck false in
local notation "M" => (orthogonalProductSplitWeylAction e).ker
local notation "Sph[" τ "]" => normalizerMultiplicityRepresentation M
  ((τ).comp (N).subtype) (Representation.trivial ℂ N ℂ)
local notation "E[" k "]" => (⋀[ℂ]^k (Jᵦ → ℂ))
local notation "L[" d "," x "]" => compactExteriorTensorOrbitSpan d x
local notation "Specht[" k "]" => (twoRowDeletionKernel (ι := Jᵦ) k).toRepresentation.comp
  (SemidirectProduct.rightHom.comp (typeB_splitWeylEquiv (J := Jᵦ)).toMonoidHom)

local instance typeBPetiteSingleTensorAddCommGroup (k : ℕ) : AddCommGroup (E[k] ⊗[ℂ] E[k]) := Module.addCommMonoidToAddCommGroup ℂ
local instance typeBPetiteSingleOrbitAddCommGroup (k : ℕ) (x : E[k] ⊗[ℂ] E[k]) : AddCommGroup ↥(L[k,x]).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _
local instance (priority := 25) typeBPetiteSingleRealModule {X : Type*} [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
local instance (priority := 25) typeBPetiteSingleScalarTower {X : Type*} [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance typeBPetiteSingleLieGroup : LieGroup Iₛ (minSmoothness ℝ 3) O[Jᵦ] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option maxHeartbeats 1600000 in
private theorem typeB_single_factor_spherical {X : Type*} [AddCommGroup X] [Module ℂ X]
    (σ : Representation ℂ O[Jᵦ] X) (k : ℕ) (hk : 2*(k+1) ≤ Fintype.card Jᵦ)
    (E : let A := specialLinearDiagonalCartan Jᵦ
      let Nₐ := specialLinearOrthogonalSubgroup Jᵦ ⊓
        Subgroup.normalizer (A : Set (Matrix.SpecialLinearGroup Jᵦ ℝ))
      Representation.Equiv
        (normalizerMultiplicityRepresentation (A.subgroupOf Nₐ)
          (σ.comp typeACompactNormalizerToOrthogonal) (Representation.trivial ℂ Nₐ ℂ))
        ((twoRowDeletionKernel (ι := Jᵦ) k).toRepresentation.comp
          (typeACompactWeylEquiv (ι := Jᵦ)).toMonoidHom)) :
    Nonempty (Representation.Equiv Sph[σ.comp π] Specht[k]) ∧
      Representation.IsIrreducible Specht[k] := by
  let s : Jᵦ ⊕ Unit ≃ Iᵦ := Equiv.sumComm Jᵦ Unit
  let qA := orthogonalProductTypeAQuotientProjection s
  let F := orthogonalProductSphericalMultiplicityEquiv_typeA_pullback s σ
  have hq : (typeACompactWeylEquiv (ι := Jᵦ)).toMonoidHom.comp qA =
      SemidirectProduct.rightHom.comp (typeB_splitWeylEquiv (J := Jᵦ)).toMonoidHom := by
    rw [orthogonalProductTypeAQuotientProjection_permutation s]
    exact orthogonalProductUnsignedWeylAction_typeB
  let D := (twoRowDeletionKernel (ι := Jᵦ) k).toRepresentation
  let A := specialLinearDiagonalCartan Jᵦ
  let Nₐ := specialLinearOrthogonalSubgroup Jᵦ ⊓
    Subgroup.normalizer (A : Set (Matrix.SpecialLinearGroup Jᵦ ℝ))
  let Mₐ := A.subgroupOf Nₐ
  let m := normalizerMultiplicityRepresentation Mₐ
    (σ.comp typeACompactNormalizerToOrthogonal) (Representation.trivial ℂ Nₐ ℂ)
  let E' : Representation.Equiv (m.comp qA) Specht[k] :=
    Representation.Equiv.mk E.toLinearEquiv (fun g ↦ by
      have he := E.isIntertwining' (qA g)
      change E.toLinearMap.comp (m (qA g)) =
        (D (typeACompactWeylEquiv (qA g))).comp E.toLinearMap at he
      have hh := DFunLike.congr_fun hq g
      change typeACompactWeylEquiv (qA g) = _ at hh
      exact he.trans (congrArg (fun w ↦ (D w).comp E.toLinearMap) hh))
  refine ⟨⟨F.symm.trans E'⟩, ?_⟩
  have hqsurj : Function.Surjective ((typeACompactWeylEquiv (ι := Jᵦ)).toMonoidHom.comp qA) :=
    (typeACompactWeylEquiv (ι := Jᵦ)).surjective.comp
      (orthogonalProductTypeANormalizerProjection_quotient_surjective s)
  rw [hq] at hqsurj
  exact
    (irreducible_comp_surjective_iff _ hqsurj D).mpr (twoRowDeletionKernel_irreducible hk)

set_option maxHeartbeats 2100000 in
/-- The squared highest exterior vector in the negative compact factor
generates a petite type. Its spherical multiplicity is the inflated
two-row Specht representation. The exterior degree is `k + 1`
because the deletion map has target the functions on `k`-subsets.

Blueprint: unitary_shimura.type_b_petite_table
-/
theorem exists_typeB_single_factor_petite (k : ℕ) (hk : k+1 ≤ (n+1)/2)
    (negativeLast : Bool) (hε : 2 * ((n+1)/2) + 1 = n+1 → negativeLast = false)
    {η : Type*} (Z : η → GroupLieAlgebra Iₖ K)
    (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := V) Z) :
    let d := k + 1
    let P := Fin ((n+1)/2)
    let 𝔨 := GroupLieAlgebra Iₛ O[Jᵦ]
    ∃ (opp : Jᵦ → Jᵦ) (ho : Function.Involutive opp) (p : P ↪ Jᵦ) (h : Jᵦ → ℝ)
      (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (hsm : IsSmoothFiniteRepresentation (I := Iₛ) inferInstance
        (compactExteriorTensorRepresentation (ι := Jᵦ) d))
      (q : Fin d × Bool ↪ Jᵦ) (c : Fin d → ℂ)
      (f : P → (Fin 2 ⊕ Fin (Fintype.card Jᵦ - 2)) ≃ Jᵦ),
      (∀ i, opp (p i) = (typeAConsecutivePairIndex (n := n) i).castSucc ∧
        p i = (typeAConsecutivePairIndex (n := n) i).succ) ∧
      (∀ x, h (opp x) = -h x) ∧ Function.Injective h ∧ StrictAnti (h ∘ p) ∧
      (∀ i, f i (.inl 0) = opp (p i) ∧ f i (.inl 1) = p i ∧
        φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (f i))
          (typeACompactPlaneRotation_zero (f i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
      let D := (complexifiedFiniteRepresentationLieHom (I := Iₛ) («K» := O[Jᵦ])
        inferInstance (compactExteriorTensorRepresentation (ι := Jᵦ) d) hsm).comp φ.symm.toLieHom
      (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) x =
        (typeAExteriorHighestWeight d negativeLast i : ℂ) • x) ∧
      (∀ i j, h j < h i → D (orthogonalPairingRootVector opp ho i j) x = 0) ∧
      let τ := (L[d,x]).toRepresentation.comp π
      ∃ hs : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ,
        Representation.IsIrreducible τ ∧ HasRepresentationLevelAtMost inferInstance τ hs Z 2 ∧
        Representation.IsIrreducible Sph[τ] ∧ Nonempty (Representation.Equiv Sph[τ] Specht[k]) := by
  classical
  intro d P 𝔨
  obtain ⟨opp, ho, p, h, φ, hsm, q, c, f, hc, hp, hh, hinj, hanti, hf, hi, hw, hr,
    ⟨hL, hs, hlevel⟩, _, _⟩ := exists_typeA_prescribedExteriorCompactType (n := n) k hk negativeLast hε
  let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
  let σ := (L[d,x]).toRepresentation
  let : Module.Finite ℂ ↥(L[d,x]).toSubmodule := hL
  have hk' : 2 * (k+1) ≤ Fintype.card Jᵦ := by rw [Fintype.card_fin]; omega
  obtain ⟨⟨G⟩, hSpecht⟩ := typeB_single_factor_spherical σ k hk'
    (typeAExteriorTensorOrbitNormalizerSphericalEquiv k q c hc hk')
  let : Representation.IsIrreducible Specht[k] := hSpecht
  have hsπ : ContMDiff Iₖ Iₛ ∞ π := contMDiff_snd
  have hpπ : Function.Surjective π := fun g ↦ ⟨(1,g),rfl⟩
  have hl : HasRepresentationLevelAtMost hL σ hs
      (fun f : Fin 2 ⊕ V ≃ Jᵦ ↦ rootCompactGenerator (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f)) 2 := by
    refine ⟨by norm_num, fun f ↦ ?_⟩
    have hV : Fintype.card V = Fintype.card Jᵦ - 2 := by
      have h := Fintype.card_congr f
      simp only [Fintype.card_sum, Fintype.card_fin] at h ⊢
      omega
    let f₀ : Fin 2 ⊕ Fin (Fintype.card Jᵦ - 2) ≃ Jᵦ :=
      (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hV).symm).trans f
    obtain ⟨g, u, hu, hg⟩ := exists_typeACompactPlaneRotation_conjugate f₀ f
    exact rotationSpectralNormBound_of_conjugate_time_sign hL σ hs
      (typeACompactPlaneRotation f₀) (typeACompactPlaneRotation f)
      (contMDiff_typeACompactPlaneRotation_cayley f₀)
      (contMDiff_typeACompactPlaneRotation_cayley f)
      (typeACompactPlaneRotation_zero f₀) (typeACompactPlaneRotation_zero f)
      g u hu hg 2 ((hlevel f₀).2 ())
  exact ⟨opp, ho, p, h, φ, hsm, q, c, f, hp, hh, hinj, hanti, hf, hw, hr, hs.comp π hsπ,
    (irreducible_comp_surjective_iff π hpπ σ).mpr hi,
    hasRepresentationLevelAtMost_orthogonalProduct_comp_snd hL σ hs Z hZ 2 hl,
    irreducible_of_representationEquiv G, ⟨G⟩⟩

end Langlands.RealCoveringGroups
