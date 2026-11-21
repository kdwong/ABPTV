import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorTensorWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDExteriorTensorWeyl
import Mathlib.RepresentationTheory.Maschke

/-! # Signed subset classes in the ambient orthogonal spherical multiplicities -/

noncomputable section

open Module Representation Set
open scoped MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

section Duality

variable {G X Y : Type*} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

private def dualIntertwiner {r : Representation ℂ G X} {s : Representation ℂ G Y}
    (f : IntertwiningMap r s) : IntertwiningMap s.dual r.dual :=
  ⟨f.toLinearMap.dualMap, fun g ↦ by
    apply LinearMap.ext
    intro ℓ
    apply LinearMap.ext
    intro x
    change ℓ (s g⁻¹ (f x)) = ℓ (f (r g⁻¹ x))
    exact congrArg ℓ (f.isIntertwining r s g⁻¹ x).symm⟩

private def selfDual_pullback {G' : Type*} [Group G']
    (r : Representation ℂ G' X) (q : G →* G') (u : r.Equiv r.dual) :
    let s : Representation ℂ G X := r.comp q
    Representation.Equiv s s.dual :=
  Representation.Equiv.mk u.toLinearEquiv (fun g ↦ by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change u (r (q g) x) y = u x (r (q g⁻¹) y)
    rw [map_inv]
    exact LinearMap.congr_fun (u.toIntertwiningMap.isIntertwining r r.dual (q g) x) y)

private theorem exists_intertwiner_retraction [Finite G]
    {r : Representation ℂ G X} {s : Representation ℂ G Y}
    (i : IntertwiningMap r s) (hi : Function.Injective i) :
    ∃ p : IntertwiningMap s r, Function.LeftInverse p i := by
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let f := IntertwiningMap.equivLinearMapAsModule r s i
  have hf : Function.Injective f := hi
  obtain ⟨g, hg⟩ := MonoidAlgebra.exists_leftInverse_of_injective f
    (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨(IntertwiningMap.equivLinearMapAsModule s r).symm g, fun x ↦ ?_⟩
  exact DFunLike.congr_fun hg x

set_option backward.isDefEq.respectTransparency false in
private theorem exists_sphericalEmbedding_of_surjective_invariants
    (M : Subgroup G) [M.Normal] [Finite ↥M] (r : Representation ℂ G X)
    (t : Representation ℂ (G ⧸ M) Y) (e : t.Equiv t.dual)
    (f : IntertwiningMap (r.quotientToInvariants M) t) (hf : Function.Surjective f) :
    ∃ j : IntertwiningMap t
      (normalizerMultiplicityRepresentation M r (Representation.trivial ℂ G ℂ)),
      Function.Injective j := by
  let : Fintype ↥M := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥M : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let b := (normalizerSphericalMultiplicityEquivDualInvariants M r).symm
  let d := dualIntertwiner f
  have hd : Function.Injective d :=
    LinearMap.dualMap_injective_of_surjective (f := f.toLinearMap) hf
  exact ⟨b.toIntertwiningMap.comp (d.comp e.toIntertwiningMap),
    b.injective.comp (hd.comp e.injective)⟩

end Duality

variable {J : Type*} [Fintype J] [LinearOrder J] [Nonempty J]

section TypeB

local notation "I" => (Unit ⊕ J)
local notation "X[" l "]" => (powersetCard J l → ℂ)
local notation "W[" T "," k "]" => (⋀[ℂ]^k (T → ℂ))
local notation "V[" r "," s "]" => (W[I,r] ⊗[ℂ] W[J,s])
set_option quotPrecheck false in
local notation "eB" => (⟨Sum.inr, Sum.inr_injective⟩ : J ↪ I)
local notation "N" => orthogonalProductSplitNormalizer eB
local notation "aB" => orthogonalProductSplitWeylAction eB
set_option quotPrecheck false in
local notation "M" => (aB).ker
set_option quotPrecheck false in
local notation "qB" => (typeB_splitWeylEquiv (J := J)).toMonoidHom
set_option quotPrecheck false in
local notation "T[" l "]" => (signedSubsetRepresentation (ι := J) l).comp qB
local notation "R[" r "," s "]" => typeBExteriorTensorRepresentation (J := J) r s
local notation "Sph[" r "," s "]" =>
  normalizerMultiplicityRepresentation M R[r,s] (Representation.trivial ℂ N ℂ)

local instance typeBSignedOccurrenceAddCommGroup (r s : ℕ) : AddCommGroup V[r,s] :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem typeB_sphericalEmbedding_of_degree (k l : ℕ) (b : Bool)
    (h : if b then k + l = Fintype.card J else l = k) :
    ∃ j : IntertwiningMap T[l] Sph[k+b.toNat,k], Function.Injective j := by
  let w := typeB_splitWeylEquiv (J := J)
  let : Finite (SignedPermutation J) :=
    Finite.of_equiv _ (SemidirectProduct.equivProd (φ := coordinateSignAction J)).symm
  let : Finite (N ⧸ M) := Finite.of_injective w w.injective
  let : Finite ↥M := typeB_splitWeylKernel_finite
  let r := R[k+b.toNat,k]
  let L := typeBExteriorDiagonalLift (J := J) k b
  let P := typeBExteriorDiagonalProjection (J := J) k b
  obtain ⟨E, hE⟩ := exists_typeBExteriorSubsetEquiv (J := J) k l b h
  let D := (L.comp E.symm.toLinearMap).codRestrict
    (Representation.invariants (r.comp (M).subtype))
    (fun f ↦ typeBExteriorDiagonalLift_mem_invariants k b _)
  let i : IntertwiningMap T[l] (r.quotientToInvariants M) :=
    ⟨D, fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      change L (E.symm (signedSubsetRepresentation l (aB g) f)) = r g (L (E.symm f))
      rw [typeBExteriorDiagonalLift_intertwines, ← map_smul]
      apply congrArg L
      apply E.injective
      rw [E.apply_symm_apply, hE, E.apply_symm_apply]⟩
  have hi : Function.Injective i := by
    intro x y hxy
    apply E.symm.injective
    have hz : L (E.symm x) = L (E.symm y) := congrArg Subtype.val hxy
    have hp := congrArg P hz
    simpa only [P, L, typeBExteriorDiagonalProjection_lift] using hp
  obtain ⟨p, hp⟩ := exists_intertwiner_retraction i hi
  exact exists_sphericalEmbedding_of_surjective_invariants M r T[l]
    (selfDual_pullback (signedSubsetRepresentation l) qB (signedSubsetRepresentationSelfDual l))
    p hp.surjective

set_option backward.isDefEq.respectTransparency false in
/-- Every type B signed subset representation occurs in one of the exterior
tensors of bounded degrees, including the joint maximal degrees.

Blueprint: unitary_shimura.orthogonal_signed_subset_occurrence
-/
theorem exists_typeBExteriorTensorSphericalEmbedding (l : ℕ) (hl : l ≤ Fintype.card J) :
    ∃ (k : ℕ) (b : Bool), 2 * (k + b.toNat) ≤ Fintype.card J + 1 ∧
      2 * k ≤ Fintype.card J ∧
      ∃ j : IntertwiningMap T[l] Sph[k+b.toNat,k], Function.Injective j := by
  by_cases h : 2 * l ≤ Fintype.card J
  · exact ⟨l, false, by simp only [Bool.toNat_false, add_zero]; omega, h,
      typeB_sphericalEmbedding_of_degree l l false rfl⟩
  · let k := Fintype.card J - l
    refine ⟨k, true, ?_, ?_, typeB_sphericalEmbedding_of_degree k l true ?_⟩
    · simp only [Bool.toNat_true, k]; omega
    · dsimp only [k]; omega
    · change k + l = Fintype.card J
      dsimp only [k]; omega

end TypeB

section TypeD

local notation "N" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
set_option quotPrecheck false in
local notation "M" => (typeD_splitWeylAction (J := J)).ker
set_option quotPrecheck false in
local notation "qD" => (typeD_splitWeylEquiv (J := J)).toMonoidHom
local notation "D" => evenSignedPermutation (ι := J)
local notation "X[" k "]" => (powersetCard J k → ℂ)
local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "R[" k "]" => typeDExteriorTensorRepresentation (J := J) k
set_option quotPrecheck false in
local notation "T[" k "]" => (signedSubsetRepresentation (ι := J) k).comp ((D).subtype.comp qD)
local notation "Sph[" k "]" =>
  normalizerMultiplicityRepresentation M R[k] (Representation.trivial ℂ N ℂ)

local instance typeDSignedOccurrenceAddCommGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- In every degree, the even signed subset representation embeds in the
spherical multiplicity of the equal orthogonal exterior tensor.

Blueprint: unitary_shimura.orthogonal_signed_subset_occurrence
-/
theorem exists_typeDExteriorTensorSphericalEmbedding (k : ℕ) :
    ∃ j : IntertwiningMap T[k] Sph[k], Function.Injective j := by
  let : Finite ↥M := typeD_splitWeylKernel_finite
  let r := R[k]
  let P := exteriorTensorDiagonal (ι := J) k
  let U := Representation.invariants (r.comp (M).subtype)
  let f : IntertwiningMap (r.quotientToInvariants M) T[k] :=
    ⟨P.comp U.subtype, fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      apply LinearMap.ext
      intro x
      exact typeDExteriorTensorDiagonal_map k g x.val⟩
  have hf : Function.Surjective f := by
    intro v
    let e := exteriorTensorDiagonalFixedEquiv (ι := J) k
    let x := e.symm v
    have hx : x.val ∈ U := by
      apply (mem_typeDExteriorTensor_invariants_iff_support k x.val).mpr
      intro p hp
      have h := (mem_exteriorTensorDiagonalSubspace_iff_fixed k x.val).mp x.property
      exact Or.inl (congrArg Subtype.val ((exteriorTensor_fixed_all_diagonal_signs_iff k x.val).mp h p hp))
    exact ⟨⟨x.val, hx⟩, e.apply_symm_apply v⟩
  exact exists_sphericalEmbedding_of_surjective_invariants M r T[k]
    (selfDual_pullback (signedSubsetRepresentation k) ((D).subtype.comp qD)
      (signedSubsetRepresentationSelfDual k)) f hf

set_option backward.isDefEq.respectTransparency false in
/-- Both complement eigenspaces occur in the middle spherical multiplicity
of the equal orthogonal exterior tensor.

Blueprint: unitary_shimura.orthogonal_signed_subset_occurrence
-/
theorem exists_typeDMiddleExteriorTensorSphericalEmbedding (k : ℕ)
    (h : 2 * k = Fintype.card J) (a : ℂ) :
    ∃ j : IntertwiningMap ((evenSignedSubsetEigenspace (ι := J) k h a).toRepresentation.comp qD)
      Sph[k], Function.Injective j := by
  let S := evenSignedSubsetEigenspace (ι := J) k h a
  let i : IntertwiningMap (S.toRepresentation.comp qD) T[k] :=
    ⟨S.toSubmodule.subtype, fun g ↦ LinearMap.ext fun x ↦ rfl⟩
  obtain ⟨j, hj⟩ := exists_typeDExteriorTensorSphericalEmbedding (J := J) k
  exact ⟨j.comp i, hj.comp Subtype.val_injective⟩

end TypeD

end Langlands.RealCoveringGroups
