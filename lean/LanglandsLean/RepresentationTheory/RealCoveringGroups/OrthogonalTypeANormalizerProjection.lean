import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSplitNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSplitNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearBlockExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorTrivialFactor

/-! # The type A quotient of the split orthogonal compact normalizer -/

noncomputable section

open Matrix
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {J T U : Type*} [Fintype J] [Fintype T] [Fintype U]
  [DecidableEq J] [DecidableEq T] [DecidableEq U]

local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "L" => (K ⊓ Subgroup.normalizer (A : Set G))
local notation "M" => Subgroup.subgroupOf A L
local notation "O[" X "]" => (Matrix.specialOrthogonalGroup X ℝ : Type _)
set_option quotPrecheck false in
local notation "shared[" s "]" =>
  (⟨fun j ↦ s (.inl j), fun _ _ h ↦ Sum.inl.inj (Equiv.injective s h)⟩ : J ↪ T)
local notation "N[" e "]" => orthogonalProductSplitNormalizer e
local notation "splitAction[" e "]" => orthogonalProductSplitWeylAction e

omit [Fintype U] [DecidableEq U] in
/-- The negative compact factor carries a homomorphism to the
type A compact normalizer of the shared coordinate set.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
def orthogonalProductTypeANormalizerProjection (e : J ↪ T) : N[e] →* ↥L := by
  let f : N[e] →* G :=
    (specialOrthogonalToSpecialLinear J).comp
      ((MonoidHom.snd O[T] O[J]).comp (N[e]).subtype)
  refine f.codRestrict L (fun g ↦ ?_)
  have hg : f g ∈ K := ⟨g.val.2, rfl⟩
  obtain ⟨σ, d, c, h₁, h₂⟩ := (orthogonalProduct_mem_splitNormalizer_iff e g.val).mp g.property
  exact ⟨hg, (mem_typeACompactNormalizer_iff hg).mpr ⟨σ, c, h₂⟩⟩

local notation "projection[" e "]" => orthogonalProductTypeANormalizerProjection e

omit [Fintype U] [DecidableEq U] in
/-- The projected permutation is the permutation component of the
split signed Weyl action.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
theorem orthogonalProductTypeANormalizerProjection_permutation (e : J ↪ T) (g : N[e]) :
    typeACompactNormalizerPermutation (ι := J) (projection[e] g) = (splitAction[e] g).right := by
  obtain ⟨σ, d, c, h₁, h₂⟩ := (orthogonalProduct_mem_splitNormalizer_iff e g.val).mp g.property
  rw [orthogonalProductSplitWeylAction_eq_of_signedColumns e g σ d c h₁ h₂]
  change typeACompactNormalizerPermutation (projection[e] g) = σ
  obtain ⟨d', hd'⟩ := typeACompactNormalizerPermutation_entries (projection[e] g)
  ext j
  by_contra hn
  have hd := hd' (typeACompactNormalizerPermutation (projection[e] g) j) j
  rw [if_pos rfl] at hd
  change g.val.2.val _ j = ((d' j : ℤ) : ℝ) at hd
  rw [h₂, if_neg hn] at hd
  exact (Int.cast_ne_zero.mpr (Units.ne_zero (d' j))) hd.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A type A compact normalizer element lifts to the matched action
on the shared coordinates. The lift has trivial Weyl sign.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
theorem exists_orthogonalProductTypeANormalizerProjection_lift (s : J ⊕ U ≃ T) (q : ↥L) :
    ∃ g : N[shared[s]], projection[shared[s]] g = q ∧
      splitAction[shared[s]] g = ⟨1, typeACompactNormalizerPermutation q⟩ := by
  let y : O[J] := typeACompactNormalizerToOrthogonal q
  let x := specialLinearExtendByIdentity s q.val
  have hy : q.val.valᵀ * q.val.val = 1 := by
    rw [← typeACompactNormalizerToOrthogonal_matrix q]
    exact (Matrix.mem_orthogonalGroup_iff' J ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp y.property).1
  have hx : x.val ∈ Matrix.specialOrthogonalGroup T ℝ := by
    apply Matrix.mem_specialOrthogonalGroup_iff.mpr
    refine ⟨(Matrix.mem_orthogonalGroup_iff' T ℝ).mpr ?_, x.property⟩
    have h₁ : (1 : Matrix T T ℝ).submatrix s s = Matrix.fromBlocks
        (1 : Matrix J J ℝ) 0 0 (1 : Matrix U U ℝ) := by
      rw [Matrix.submatrix_one_equiv, Matrix.fromBlocks_one]
    simpa only [mul_one] using specialLinearExtendByIdentity_preserves_form s 1 1 1 h₁
      q.val (by simpa only [mul_one] using hy)
  let z : O[T] := ⟨x.val, hx⟩
  let σ := typeACompactNormalizerPermutation q
  obtain ⟨d, hd⟩ := typeACompactNormalizerPermutation_entries q
  have hleft (a : T) (j : J) : z.val a (shared[s] j) =
      if a = shared[s] (σ j) then ((d j : ℤ) : ℝ) else 0 := by
    obtain ⟨a, rfl⟩ := s.surjective a
    change x.val (s a) (s (.inl j)) =
      if s a = s (.inl (σ j)) then ((d j : ℤ) : ℝ) else 0
    rw [show x.val = (Matrix.fromBlocks q.val.val 0 0 (1 : Matrix U U ℝ)).submatrix
      s.symm s.symm from specialLinearExtendByIdentity_matrix s q.val]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    cases a with
    | inl i => simpa only [Matrix.fromBlocks_apply₁₁, Sum.inl.injEq] using hd i j
    | inr u => simp
  have hright (i j : J) : y.val i j = if i = σ j then ((d j : ℤ) : ℝ) else 0 := by
    change (typeACompactNormalizerToOrthogonal q).val i j = _
    rw [typeACompactNormalizerToOrthogonal_matrix]
    exact hd i j
  let g : N[shared[s]] := ⟨(z, y),
    (orthogonalProduct_mem_splitNormalizer_iff _ _).mpr ⟨σ, d, d, hleft, hright⟩⟩
  refine ⟨g, ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    change (typeACompactNormalizerToOrthogonal q).val = q.val.val
    exact typeACompactNormalizerToOrthogonal_matrix q
  · rw [orthogonalProductSplitWeylAction_eq_of_signedColumns _ g σ d d hleft hright]
    apply SemidirectProduct.ext
    · funext j
      change d (σ.symm j) * d (σ.symm j) = 1
      rcases Int.units_eq_one_or (d (σ.symm j)) with h | h <;> simp [h]
    · rfl

set_option backward.isDefEq.respectTransparency false in
/-- The split Weyl kernel maps onto the type A compact Cartan
intersection under the negative compact projection.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
theorem orthogonalProductTypeANormalizerProjection_map_kernel (s : J ⊕ U ≃ T) :
    ((splitAction[shared[s]]).ker).map (projection[shared[s]]) = M := by
  apply le_antisymm
  · intro q hq
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hq
    rw [← typeACompactNormalizerPermutation_ker]
    change typeACompactNormalizerPermutation (projection[shared[s]] g) = 1
    rw [orthogonalProductTypeANormalizerProjection_permutation, show splitAction[shared[s]] g = 1 from hg]
    rfl
  · intro q hq
    have hq' : typeACompactNormalizerPermutation q = 1 := by
      rw [← typeACompactNormalizerPermutation_ker] at hq
      exact hq
    obtain ⟨g, hproj, hweyl⟩ := exists_orthogonalProductTypeANormalizerProjection_lift s q
    apply Subgroup.mem_map.mpr
    refine ⟨g, ?_, hproj⟩
    change splitAction[shared[s]] g = 1
    rw [hweyl, hq']
    rfl

/-- Projection to the negative factor on the compact normalizer quotients.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
abbrev orthogonalProductTypeAQuotientProjection (s : J ⊕ U ≃ T) :
    (N[shared[s]] ⧸ (splitAction[shared[s]]).ker) →* (↥L ⧸ M) :=
  QuotientGroup.map (splitAction[shared[s]]).ker M (projection[shared[s]])
    ((Subgroup.map_le_iff_le_comap).mp
      (le_of_eq (orthogonalProductTypeANormalizerProjection_map_kernel s)))

local notation "quotientProjection[" s "]" => orthogonalProductTypeAQuotientProjection s

omit [Fintype U] [DecidableEq U] in
/-- The permutation component of the signed split Weyl action descends
to the quotient by the split Cartan kernel.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
def orthogonalProductUnsignedWeylAction (e : J ↪ T) :
    (N[e] ⧸ (splitAction[e]).ker) →* Equiv.Perm J :=
  QuotientGroup.lift (splitAction[e]).ker
    (SemidirectProduct.rightHom.comp (splitAction[e])) (fun g hg ↦ by
      change SemidirectProduct.rightHom (splitAction[e] g) = 1
      rw [show splitAction[e] g = 1 from hg, map_one])

omit [Fintype U] [DecidableEq U] in
@[simp] theorem orthogonalProductUnsignedWeylAction_mk (e : J ↪ T) (g : N[e]) :
    orthogonalProductUnsignedWeylAction e (QuotientGroup.mk g) = (splitAction[e] g).right :=
  rfl

omit [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] in
/-- In type B, the unsigned action is the permutation projection of
the canonical signed Weyl identification.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
theorem orthogonalProductUnsignedWeylAction_typeB [Nonempty J] :
    orthogonalProductUnsignedWeylAction (Function.Embedding.inr : J ↪ Unit ⊕ J) =
      SemidirectProduct.rightHom.comp (typeB_splitWeylEquiv (J := J)).toMonoidHom := by
  apply MonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

omit [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] in
/-- Restriction of the signed Weyl action to the even signed permutation
group preserves its kernel.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
theorem typeD_splitWeylAction_ker_eq_splitAction :
    (typeD_splitWeylAction (J := J)).ker =
      (orthogonalProductSplitWeylAction (Function.Embedding.refl J)).ker := by
  ext g
  change typeD_splitWeylAction g = 1 ↔ orthogonalProductSplitWeylAction (Function.Embedding.refl J) g = 1
  exact Subtype.ext_iff

omit [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] in
/-- In type D, the unsigned action is the permutation projection of
the canonical even signed Weyl identification.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
theorem orthogonalProductUnsignedWeylAction_typeD [Nonempty J] :
    let q := QuotientGroup.quotientMulEquivOfEq (typeD_splitWeylAction_ker_eq_splitAction (J := J))
    (orthogonalProductUnsignedWeylAction (Function.Embedding.refl J)).comp q.toMonoidHom =
      SemidirectProduct.rightHom.comp ((evenSignedPermutation (ι := J)).subtype.comp
        (typeD_splitWeylEquiv (J := J)).toMonoidHom) := by
  intro q
  apply MonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- The type A quotient map has the same permutation component as the signed
Weyl action on the split directions.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
theorem orthogonalProductTypeAQuotientProjection_permutation [Nonempty J] (s : J ⊕ U ≃ T) :
    (typeACompactWeylEquiv (ι := J)).toMonoidHom.comp quotientProjection[s] =
      orthogonalProductUnsignedWeylAction (shared[s]) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact orthogonalProductTypeANormalizerProjection_permutation (shared[s]) g

/-- The map to the type A compact normalizer quotient is surjective.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
theorem orthogonalProductTypeANormalizerProjection_quotient_surjective (s : J ⊕ U ≃ T) :
    Function.Surjective quotientProjection[s] := by
  intro w
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨g, hg, _⟩ := exists_orthogonalProductTypeANormalizerProjection_lift s q
  exact ⟨QuotientGroup.mk g, congrArg (QuotientGroup.mk : ↥L → ↥L ⧸ M) hg⟩

set_option backward.isDefEq.respectTransparency false in
/-- When the split normalizer acts through its negative factor,
its full spherical multiplicity is the pullback of the type A
spherical multiplicity along the quotient projection.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
def orthogonalProductSphericalMultiplicityEquiv_typeA_pullback (s : J ⊕ U ≃ T)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ O[J] V) :
    let e := shared[s]
    let N := N[e]
    let Q := (splitAction[e]).ker
    let p := (MonoidHom.snd O[T] O[J]).comp N.subtype
    let ρ' := ρ.comp typeACompactNormalizerToOrthogonal
    Representation.Equiv
      ((normalizerMultiplicityRepresentation M ρ' (Representation.trivial ℂ ↥L ℂ)).comp
        quotientProjection[s])
      (normalizerMultiplicityRepresentation Q (ρ.comp p) (Representation.trivial ℂ N ℂ)) := by
  intro e N Q p ρ'
  have hproj : (typeACompactNormalizerToOrthogonal (ι := J)).comp (projection[shared[s]]) = p := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    exact typeACompactNormalizerToOrthogonal_matrix (projection[shared[s]] g)
  have hρ : ρ'.comp (projection[shared[s]]) = ρ.comp p := by
    change (ρ.comp typeACompactNormalizerToOrthogonal).comp (projection[shared[s]]) = _
    rw [MonoidHom.comp_assoc, hproj]
  rw [← hρ]
  exact normalizerSphericalMultiplicityEquiv_comp_of_map_eq Q M (projection[shared[s]])
    (orthogonalProductTypeANormalizerProjection_map_kernel s) ρ'

set_option backward.isDefEq.respectTransparency false in
/-- If the positive orthogonal factor is irreducible and acts
trivially, the full spherical multiplicity of the compact tensor
product is the pullback of the type A multiplicity of the negative
factor along the quotient projection.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
theorem exists_orthogonalProductSphericalMultiplicityEquiv_typeA_of_trivial_positive
    (s : J ⊕ U ≃ T) {X V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ O[T] X) [Representation.IsIrreducible σ] (hσ : σ = 1)
    (ρ : Representation ℂ O[J] V) :
    let e := shared[s]
    let N := N[e]
    let Q := (splitAction[e]).ker
    let p₁ := (MonoidHom.fst O[T] O[J]).comp N.subtype
    let p₂ := (MonoidHom.snd O[T] O[J]).comp N.subtype
    let ρ' := ρ.comp typeACompactNormalizerToOrthogonal
    Nonempty (Representation.Equiv
      ((normalizerMultiplicityRepresentation M ρ' (Representation.trivial ℂ ↥L ℂ)).comp
        quotientProjection[s])
      (normalizerMultiplicityRepresentation Q (Representation.tprod (σ.comp p₁) (ρ.comp p₂))
        (Representation.trivial ℂ N ℂ))) := by
  intro e N Q p₁ p₂ ρ'
  obtain ⟨F⟩ := exists_tensorEquiv_comp_of_trivial_left p₁ p₂ σ ρ hσ
  exact ⟨(orthogonalProductSphericalMultiplicityEquiv_typeA_pullback s ρ).trans
    (normalizerSphericalMultiplicityEquiv_precomp Q F)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
omit [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] in
/-- In equal dimension with trivial negative action, the spherical
multiplicity is pulled back from the type A multiplicity of the positive factor.

Blueprint: unitary_shimura.orthogonal_type_a_normalizer_projection
-/
theorem exists_typeD_sphericalMultiplicityEquiv_typeA_of_trivial_negative
    {X V : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ O[J] V) (σ : Representation ℂ O[J] X)
    [Representation.IsIrreducible σ] (hσ : σ = 1) :
    let s := Equiv.sumEmpty J PEmpty
    let e := Function.Embedding.refl J
    let N := N[e]
    let Q := (splitAction[e]).ker
    let p₁ := (MonoidHom.fst O[J] O[J]).comp N.subtype
    let p₂ := (MonoidHom.snd O[J] O[J]).comp N.subtype
    let ρ' := ρ.comp typeACompactNormalizerToOrthogonal
    let q := QuotientGroup.map Q M (projection[e])
      ((Subgroup.map_le_iff_le_comap).mp
        (le_of_eq (orthogonalProductTypeANormalizerProjection_map_kernel s)))
    Nonempty (Representation.Equiv
      ((normalizerMultiplicityRepresentation M ρ' (Representation.trivial ℂ ↥L ℂ)).comp
        q)
      (normalizerMultiplicityRepresentation Q (Representation.tprod (ρ.comp p₁) (σ.comp p₂))
        (Representation.trivial ℂ N ℂ))) := by
  intro s e N Q p₁ p₂ ρ' q
  let f : N ≃* N := typeD_splitNormalizer_exchange
  have hf (g : N) : splitAction[e] (f g) = splitAction[e] g := typeD_splitWeylAction_exchange g
  have hk : Q.map f.toMonoidHom = Q := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      change splitAction[e] (f x) = 1
      rwa [hf]
    · intro hg
      refine ⟨f.symm g, ?_, f.apply_symm_apply g⟩
      change splitAction[e] (f.symm g) = 1
      rw [← hf, f.apply_symm_apply]
      exact hg
  let fQ := QuotientGroup.map Q Q f.toMonoidHom
    ((Subgroup.map_le_iff_le_comap).mp (le_of_eq hk))
  have hfQ : fQ = MonoidHom.id (N ⧸ Q) := by
    apply MonoidHom.ext
    intro w
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    change (QuotientGroup.mk (f g) : N ⧸ Q) = QuotientGroup.mk g
    apply QuotientGroup.eq.mpr
    change splitAction[e] ((f g)⁻¹ * g) = 1
    rw [map_mul, map_inv, hf, inv_mul_cancel]
  let E := normalizerSphericalMultiplicityEquiv_comp_of_map_eq Q Q f.toMonoidHom hk (ρ.comp p₂)
  have hcomp : (ρ.comp p₂).comp f.toMonoidHom = ρ.comp p₁ := by
    ext g : 1
    rfl
  have E' : Representation.Equiv
      (normalizerMultiplicityRepresentation Q (ρ.comp p₂) (Representation.trivial ℂ N ℂ))
      (normalizerMultiplicityRepresentation Q (ρ.comp p₁) (Representation.trivial ℂ N ℂ)) := by
    have hE : Representation.Equiv
      ((normalizerMultiplicityRepresentation Q (ρ.comp p₂) (Representation.trivial ℂ N ℂ)).comp
        fQ) (normalizerMultiplicityRepresentation Q ((ρ.comp p₂).comp f.toMonoidHom)
          (Representation.trivial ℂ N ℂ)) := E
    rw [hfQ, MonoidHom.comp_id] at hE
    exact hcomp ▸ hE
  let F : Representation.Equiv (Representation.tprod (ρ.comp p₁) (σ.comp p₂))
      (Representation.tprod (σ.comp p₂) (ρ.comp p₁)) :=
    Representation.Equiv.mk (TensorProduct.comm ℂ V X) (fun g ↦ by
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
        TensorProduct.map_tmul, TensorProduct.comm_tmul])
  obtain ⟨removeTrivial⟩ := exists_tensorEquiv_comp_of_trivial_left p₂ p₁ σ ρ hσ
  exact ⟨(orthogonalProductSphericalMultiplicityEquiv_typeA_pullback s ρ).trans
    (E'.trans (normalizerSphericalMultiplicityEquiv_precomp Q (F.trans removeTrivial)))⟩

end Langlands.RealCoveringGroups
