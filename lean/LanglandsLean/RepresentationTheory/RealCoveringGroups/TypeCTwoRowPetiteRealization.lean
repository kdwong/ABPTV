import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowDeletionSelfDual
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMixedExteriorTensor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRealization

/-! # Realization of inflated two-row classes in type C -/

noncomputable section

open Module Representation Set
open scoped BigOperators Manifold ContDiff TensorProduct Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

local notation "A" => symplecticDiagonalMatrixSubgroup ι
local notation "KC" => symplecticOrthogonalSubgroup ι
set_option quotPrecheck false in
local notation "N" => (symplecticOrthogonalSubgroup ι ⊓ Subgroup.normalizer
  (symplecticDiagonalMatrixSubgroup ι : Set (Matrix.symplecticGroup ι ℝ)))
set_option quotPrecheck false in
local notation "D" => (symplecticDiagonalMatrixSubgroup ι).subgroupOf N
set_option quotPrecheck false in
local notation "q" => SemidirectProduct.rightHom.comp (typeCCompactWeylEquiv (ι := ι)).toMonoidHom
local notation "W[" k "]" => (⋀[ℂ]^k (ι → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "r[" k "]" => symplecticCompactMixedExteriorTensorRepresentation (ι := ι) k
set_option quotPrecheck false in
local notation "T[" k "]" => ((twoRowDeletionKernel (ι := ι) k).toRepresentation.comp q)

local instance typeCTwoRowTensorComplexModule (j : ℕ) : Module ℂ V[j] :=
  TensorProduct.instModule
local instance typeCTwoRowTensorAddCommGroup (j : ℕ) : AddCommGroup V[j] :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance typeCTwoRowTensorRealModule (j : ℕ) : Module ℝ V[j] :=
  Module.restrictScalars ℝ ℂ V[j]
local instance typeCTwoRowTensorScalarTower (j : ℕ) : IsScalarTower ℝ ℂ V[j] :=
  IsScalarTower.restrictScalars ℝ ℂ V[j]

set_option backward.isDefEq.respectTransparency false in
private def typeC_twoRow_dualSubsetEmbedding (k : ℕ) :
    IntertwiningMap T[k] (Representation.dual ((unsignedSubsetRepresentation (ι := ι) (k + 1)).comp q)) where
  toLinearMap := (dotProductBilin (R := ℂ) (S := ℂ)).comp
    (twoRowDeletionKernel (ι := ι) k).toSubmodule.subtype
  isIntertwining' := by
    intro w
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    let s := subsetPermutation (k + 1) (q w)
    change (∑ S, x.val (s.symm S) * y S) =
      ∑ S, x.val S * y ((subsetPermutation (k + 1) (q w⁻¹)).symm S)
    rw [map_inv]
    have h (S : powersetCard ι (k + 1)) :
        (subsetPermutation (k + 1) (q w)⁻¹).symm S = s S := rfl
    simp_rw [h]
    simpa only [Equiv.symm_apply_apply] using
      (Equiv.sum_comp s (fun S ↦ x.val (s.symm S) * y S)).symm

omit [LinearOrder ι] in
set_option backward.isDefEq.respectTransparency false in
private theorem typeC_twoRow_dualSubsetEmbedding_injective (k : ℕ) :
    Function.Injective (typeC_twoRow_dualSubsetEmbedding (ι := ι) k) := by
  classical
  apply (injective_iff_map_eq_zero (typeC_twoRow_dualSubsetEmbedding (ι := ι) k).toLinearMap).mpr
  intro x hx
  apply Subtype.ext
  funext S
  let v : powersetCard ι (k + 1) → ℂ := Pi.single S 1
  have h := LinearMap.congr_fun hx v
  change (∑ U : powersetCard ι (k + 1), x.val U * v U) = 0 at h
  simpa [v, Pi.single_apply, mul_ite] using h

set_option backward.isDefEq.respectTransparency false in
/-- The inflated two-row representation embeds in the spherical Weyl
multiplicity of the mixed exterior tensor in its corresponding degree.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem exists_typeC_twoRow_mixedExteriorTensor_embedding (k : ℕ) :
    ∃ j : IntertwiningMap T[k]
      (compactMultiplicityRepresentation (μ := r[k+1]) (trivial_comp_cartan_inclusion A KC)),
      Function.Injective j := by
  let : Finite ↥(A ⊓ KC) := finite_typeCCompactCartanIntersection
  let e := (normalizerCartanIntersectionEquiv A KC).trans (MulEquiv.subgroupCongr (inf_comm KC A))
  let : Finite ↥D := Finite.of_equiv ↥(A ⊓ KC) e.symm.toEquiv
  let : Fintype ↥D := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥D : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let f := sphericalCompactMultiplicityEquivDualInvariants A KC r[k+1]
  let E := f.trans (representationContragredientEquiv
    (typeCCompactMixedExteriorTensorFixedEquiv (ι := ι) (k + 1)))
  exact ⟨E.symm.toIntertwiningMap.comp (typeC_twoRow_dualSubsetEmbedding k),
    E.symm.injective.comp (typeC_twoRow_dualSubsetEmbedding_injective k)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The spherical multiplicity of the mixed exterior contraction kernel
is the two-row deletion representation inflated to the compact Weyl group.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
def typeCCompactMixedContractionKernelSphericalEquiv (k : ℕ) :
    Representation.Equiv
      (compactMultiplicityRepresentation
        (μ := (typeC_mixedExteriorTensorContraction (ι := ι) k).ker.toRepresentation)
        (trivial_comp_cartan_inclusion A KC)) T[k] := by
  let : Finite ↥(A ⊓ KC) := finite_typeCCompactCartanIntersection
  let e := (normalizerCartanIntersectionEquiv A KC).trans (MulEquiv.subgroupCongr (inf_comm KC A))
  let : Finite ↥D := Finite.of_equiv ↥(A ⊓ KC) e.symm.toEquiv
  let : Fintype ↥D := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥D : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let ρ := (twoRowDeletionKernel (ι := ι) k).toRepresentation
  let : AddCommGroup ↥(twoRowDeletionKernel (ι := ι) k).toSubmodule :=
    (twoRowDeletionKernel (ι := ι) k).toSubmodule.addCommGroup
  let b := twoRowDeletionKernelSelfDual (ι := ι) k
  let h : Representation.Equiv T[k] (Representation.dual T[k]) :=
    Representation.Equiv.mk b.toLinearEquiv (fun w ↦ by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      have he := LinearMap.congr_fun
        (b.toIntertwiningMap.isIntertwining ρ ρ.dual (q w) x) y
      change b (ρ (q w) x) y = b x (ρ (q w)⁻¹ y) at he
      change b (ρ (q w) x) y = b x (ρ (q w⁻¹) y)
      rw [map_inv, he])
  let f := sphericalCompactMultiplicityEquivDualInvariants A KC
    (typeC_mixedExteriorTensorContraction (ι := ι) k).ker.toRepresentation
  let E := typeCCompactMixedContractionKernelFixedEquiv (ι := ι) k
  let μ := (typeC_mixedExteriorTensorContraction (ι := ι) k).ker.toRepresentation
  let ν := (compactNormalizerTypeRestriction A KC μ).quotientToInvariants D
  let j : Representation.Equiv ν.dual (Representation.dual T[k]) := by
    refine Representation.Equiv.mk E.toLinearEquiv.symm.dualMap ?_
    intro g
    apply LinearMap.ext
    intro l
    apply LinearMap.ext
    intro y
    change l (ν g⁻¹ (E.symm y)) = l (E.symm (T[k] g⁻¹ y))
    exact congrArg l (E.symm.toIntertwiningMap.isIntertwining _ _ g⁻¹ y).symm
  exact f.trans (j.trans h.symm)

set_option backward.isDefEq.respectTransparency false in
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
  rw [irreducible_iff_isSimpleModule_asModule] at ht ⊢
  let e := typeCCompactMixedContractionKernelSphericalEquiv (ι := ι) k
  let f := LinearEquiv.ofBijective
    (IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap) e.bijective
  have h := (LinearEquiv.isSimpleModule_iff f).mpr ht
  exact h

variable {κ E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)]
  [CompactSpace ↥(symplecticOrthogonalSubgroup ι)] [T2Space ↥(symplecticOrthogonalSubgroup ι)]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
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
  let hV : Module.Finite ℂ V[k+1] := Module.Finite.of_basis
    (Basis.tensorProduct ((Pi.basisFun ℂ ι).exteriorPower (k + 1))
      ((Pi.basisFun ℂ ι).exteriorPower (k + 1)))
  obtain ⟨h, hlevel⟩ := exists_smooth_level_two_symplecticCompactMixedExteriorTensor
    (k + 1) hV hEntry γ hs h0
    (fun a ↦ typeCCompactRootRotation_exteriorWeights (k + 1) (p a) (l a) (hpl a)
      (γ a) (c a) (hc a) (hγ a))
  obtain ⟨j, hj⟩ := exists_typeC_twoRow_mixedExteriorTensor_embedding (ι := ι) k
  exact weylTypeMk_mem_sphericalPetiteWeylConstituents_of_embedding A KC
    r[k+1] hV h _ hlevel T[k] hT j hj

end Langlands.RealCoveringGroups
