import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalTypeANormalizerProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityMap
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerTensorUnit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerTensorHom
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinCartan

/-! # The single-factor normalizer comparison for the covering type D table -/

noncomputable section

open Matrix RealCoveringGroup Representation

namespace Langlands.RealCoveringGroups

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

variable {n : ℕ}
variable {L E : Type*} [Group L] [Group E]

local notation "J" => Fin (n + 1)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "Nₘ" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
local notation "W" => evenSignedPermutation (ι := J)
local notation "Nₐ" => (K ⊓ Subgroup.normalizer (A : Set SL) : Subgroup SL)

local notation "Kc[" c "]" => AlgebraicDoubleCover.preimage c K
local notation "pR[" c "]" => AlgebraicDoubleCover.proj (typeACompactOrthogonalCover c)
local notation "Nc[" c "]" =>
  (Kc[c] ⊓ Subgroup.normalizer (AlgebraicDoubleCover.preimage c A : Set E) : Subgroup E)
local notation "Dc[" c "]" => Subgroup.subgroupOf (AlgebraicDoubleCover.preimage c A) Nc[c]
local notation "N[" c "," pl "]" => Subgroup.comap (MonoidHom.prodMap pl pR[c]) Nₘ

/-- The Weyl action of a pair in the covered normalizer is the action
of its two projected signed permutations on the split coordinates. -/
def typeDSpinNormalizerWeylAction
    (C : AlgebraicDoubleCover SL E) (pL : L →* SO) : N[C,pL] →* W :=
  (typeD_splitWeylAction («J» := J)).comp ((pL.prodMap pR[C]).subgroupComap Nₘ)

local notation "w[" c "," pl "]" => typeDSpinNormalizerWeylAction c pl
local notation "D[" c "," pl "]" => MonoidHom.ker w[c,pl]

/-- Project the covering type D Cartan to the inducing Cartan of the
right special linear comparison group. -/
def typeDSpinRightCartanProjection
    (C : AlgebraicDoubleCover SL E) (CL : AlgebraicDoubleCover SO L) :
    (typeDSpinNormalizerWeylAction C CL.proj).ker →*
    C.preimage (A ⊓ K) :=
  (typeACoveredCartanOrthogonalEquiv C).symm.toMonoidHom.comp
    ((spinCartanSnd _ _).comp (spinProductNormalizerCartanEquiv CL (typeACompactOrthogonalCover C)).toMonoidHom)

theorem typeDSpinRightCartanProjection_surjective
    (C : AlgebraicDoubleCover SL E) (CL : AlgebraicDoubleCover SO L) :
    Function.Surjective (typeDSpinRightCartanProjection C CL) :=
  (typeACoveredCartanOrthogonalEquiv C).symm.surjective.comp
    ((spinCartanSnd_surjective _ _).comp (spinProductNormalizerCartanEquiv CL (typeACompactOrthogonalCover C)).surjective)

theorem typeDSpinRightCartanProjection_compact
    (C : AlgebraicDoubleCover SL E) (CL : AlgebraicDoubleCover SO L)
    (g : (typeDSpinNormalizerWeylAction C CL.proj).ker) :
    Subgroup.inclusion (show C.preimage (A ⊓ K) ≤ Kc[C] from fun _ h ↦ h.2)
        (typeDSpinRightCartanProjection C CL g) = g.val.val.2 := rfl

private theorem covered_typeANormalizer_eq_comap
    (C : AlgebraicDoubleCover SL E) :
    Nc[C] = (Nₐ).comap C.proj := by
  change (K).comap C.proj ⊓ Subgroup.normalizer ((A).comap C.proj : Set E) =
    (K ⊓ Subgroup.normalizer (A : Set SL)).comap C.proj
  rw [← Subgroup.comap_normalizer_eq_of_surjective A C.surjective, Subgroup.comap_inf]

private def typeDSpinNormalizerMatrixProjection
    (C : AlgebraicDoubleCover SL E) (pL : L →* SO) : N[C,pL] →* Nₘ :=
  (pL.prodMap pR[C]).subgroupComap Nₘ

local notation "m[" c "," pl "]" => typeDSpinNormalizerMatrixProjection c pl

/-- The second compact factor of the covered split normalizer lies in
the covered special linear compact normalizer for that factor. -/
def typeDSpinNormalizerToCoveredA
    (C : AlgebraicDoubleCover SL E) (pL : L →* SO) : N[C,pL] →* Nc[C] := by
  let fA := (Kc[C]).subtype.comp ((MonoidHom.snd L Kc[C]).comp (N[C,pL]).subtype)
  refine fA.codRestrict Nc[C] (fun g ↦ ?_)
  rw [covered_typeANormalizer_eq_comap]
  change C.proj g.val.2.val ∈ Nₐ
  rw [← typeACompactOrthogonalCover_project_in_ambient]
  exact (orthogonalProductTypeANormalizerProjection
    (Function.Embedding.refl J) (m[C,pL] g)).property

local notation "pA[" c "," pl "]" => typeDSpinNormalizerToCoveredA c pl

set_option quotPrecheck false in
/-- The right factor projection induces the permutation component of
the even signed Weyl action. -/
theorem typeDSpinNormalizerToCoveredA_permutation
    (C : AlgebraicDoubleCover SL E) (pL : L →* SO) (g : N[C,pL]) :
    coveredTypeACompactWeylEquiv C (QuotientGroup.mk (pA[C,pL] g)) = (w[C,pL] g).val.right := by
  let x := orthogonalProductTypeANormalizerProjection (Function.Embedding.refl J) (m[C,pL] g)
  have hg : C.proj (pA[C,pL] g).val ∈ Nₐ := by
    change (pA[C,pL] g).val ∈ (Nₐ).comap C.proj
    rw [← covered_typeANormalizer_eq_comap C]
    exact (pA[C,pL] g).property
  let gA : Nₐ := ⟨C.proj (pA[C,pL] g).val, hg⟩
  change typeACompactWeylEquiv (QuotientGroup.mk gA) = _
  have hx : gA = x :=
    Subtype.ext ((typeACompactOrthogonalCover_project_in_ambient C g.val.2).symm)
  rw [hx, typeACompactWeylEquiv_mk]
  exact orthogonalProductTypeANormalizerProjection_permutation (Function.Embedding.refl J) (m[C,pL] g)

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
/-- The split compact Cartan projects onto the covered diagonal sign
subgroup in the right factor. Each sign matrix lifts in the left
factor with the same projected signs. -/
theorem typeDSpinNormalizerToCoveredA_map_cartan
    (C : AlgebraicDoubleCover SL E) (pL : L →* SO) (hL : Function.Surjective pL) :
    (D[C,pL]).map pA[C,pL] = Dc[C] := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mp
    apply (coveredTypeACompactWeylEquiv C).injective
    rw [typeDSpinNormalizerToCoveredA_permutation, map_one,
      show w[C,pL] g = 1 from hg]
    rfl
  · intro g hg
    have hgA : C.proj g.val ∈ A := hg
    let y : Kc[C] := ⟨g.val, g.property.1⟩
    let q := pR[C] y
    have hq : q ∈ (diagonalSignsToSpecialOrthogonal (ι := J)).range := by
      change (typeACompactOrthogonalCover C).proj y ∈
        (diagonalSignsToSpecialOrthogonal (ι := J)).range
      rw [← typeA_diagonalCartan_comap_specialOrthogonal (n := n + 1)]
      change specialOrthogonalToSpecialLinear J ((typeACompactOrthogonalCover C).proj y) ∈ A
      rw [typeACompactOrthogonalCover_project_in_ambient]
      exact hgA
    obtain ⟨d, hd⟩ := hq
    have hcol (i j : J) : q.val i j = if i = j then ((d.val j : ℤ) : ℝ) else 0 := by
      rw [← hd]
      change (Matrix.diagonal (fun k ↦ ((d.val k : ℤ) : ℝ))) i j = _
      by_cases h : i = j <;> simp [h, Matrix.diagonal_apply]
    obtain ⟨u, hu⟩ := hL q
    let v : N[C,pL] := ⟨(u, y), by
      change (pL u, pR[C] y) ∈ Nₘ
      rw [hu]
      exact (orthogonalProduct_mem_splitNormalizer_iff _ _).mpr ⟨1, d.val, d.val, hcol, hcol⟩⟩
    refine ⟨v, ?_, Subtype.ext rfl⟩
    change w[C,pL] v = 1
    apply Subtype.ext
    change orthogonalProductSplitWeylAction (Function.Embedding.refl J) (m[C,pL] v) = 1
    apply (orthogonalProductSplitWeylAction_mem_ker_iff _ (m[C,pL] v)).mpr
    refine ⟨d.val, ?_, hcol⟩
    intro i j
    change (pL u).val i j = _
    rw [hu]
    exact hcol i j

set_option quotPrecheck false in
/-- A compact type and its extending spin type, both acting in the
right factor, have the covered type A multiplicity inflated to the
even signed permutation quotient. This identifies the full Weyl
actions on the actual intertwiner spaces. -/
def typeDSpinSingleFactorMultiplicityEquiv
    (C : AlgebraicDoubleCover SL E) (pL : L →* SO)
    (hL : Function.Surjective pL)
    {F V X : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X]
    (μ : Representation ℂ Kc[C] V) (δ₀ : Representation ℂ Kc[C] F)
    (σ : Representation ℂ (Equiv.Perm J) X)
    (e : Representation.Equiv
      (normalizerMultiplicityRepresentation Dc[C]
        (μ.comp (Subgroup.inclusion (inf_le_left : Nc[C] ≤ Kc[C])))
        (δ₀.comp (Subgroup.inclusion (inf_le_left : Nc[C] ≤ Kc[C]))))
      (σ.comp (coveredTypeACompactWeylEquiv C).toMonoidHom)) :
    Representation.Equiv
      (normalizerMultiplicityRepresentation D[C,pL]
        (μ.comp ((MonoidHom.snd L Kc[C]).comp (N[C,pL]).subtype))
        (δ₀.comp ((MonoidHom.snd L Kc[C]).comp (N[C,pL]).subtype)))
      (σ.comp ((SemidirectProduct.rightHom.comp (W).subtype).comp
        (QuotientGroup.kerLift w[C,pL]))) := by
  let hm := typeDSpinNormalizerToCoveredA_map_cartan C pL hL
  let q := QuotientGroup.map D[C,pL] Dc[C] pA[C,pL] ((Subgroup.map_le_iff_le_comap).mp hm.le)
  let a := μ.comp (Subgroup.inclusion (inf_le_left : Nc[C] ≤ Kc[C]))
  let b := δ₀.comp (Subgroup.inclusion (inf_le_left : Nc[C] ≤ Kc[C]))
  let F := normalizerMultiplicityEquiv_comp_of_map_eq D[C,pL] Dc[C] pA[C,pL] hm a b
  refine F.symm.trans (Representation.Equiv.mk e.toLinearEquiv (fun x ↦ ?_))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change e.toLinearMap.comp (normalizerMultiplicityRepresentation Dc[C] a b
    (QuotientGroup.mk (pA[C,pL] g))) = (σ (w[C,pL] g).val.right).comp e.toLinearMap
  rw [← typeDSpinNormalizerToCoveredA_permutation]
  exact e.isIntertwining' (q (QuotientGroup.mk g))

set_option quotPrecheck false in
/-- A right-factor tensor restriction from Lemma 12.2 is a tensor
restriction on the covered type D normalizer. -/
def typeDSpinSingleFactorTensorEquiv
    (C : AlgebraicDoubleCover SL E) (pL : L →* SO)
    {F V X : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X]
    (μ : Representation ℂ Kc[C] V) (δ₀ : Representation ℂ Kc[C] F)
    (σ : Representation ℂ (Equiv.Perm J) X)
    (T : Representation.Equiv
      (normalizerTensorRepresentation Dc[C]
        (δ₀.comp (Subgroup.inclusion (inf_le_left : Nc[C] ≤ Kc[C])))
        (σ.comp (coveredTypeACompactWeylEquiv C).toMonoidHom))
      (μ.comp (Subgroup.inclusion (inf_le_left : Nc[C] ≤ Kc[C])))) :
    Representation.Equiv
      (normalizerTensorRepresentation D[C,pL]
        (δ₀.comp ((MonoidHom.snd L Kc[C]).comp (N[C,pL]).subtype))
        (σ.comp ((SemidirectProduct.rightHom.comp (W).subtype).comp (QuotientGroup.kerLift w[C,pL]))))
      (μ.comp ((MonoidHom.snd L Kc[C]).comp (N[C,pL]).subtype)) := by
  exact normalizerTensorEquiv_pullback Dc[C] D[C,pL] pA[C,pL]
    (coveredTypeACompactWeylEquiv C).toMonoidHom
    ((SemidirectProduct.rightHom.comp (W).subtype).comp (QuotientGroup.kerLift w[C,pL]))
    (typeDSpinNormalizerToCoveredA_permutation C pL)
    (δ₀.comp (Subgroup.inclusion inf_le_left)) σ
    (μ.comp (Subgroup.inclusion inf_le_left)) T

end Langlands.RealCoveringGroups
