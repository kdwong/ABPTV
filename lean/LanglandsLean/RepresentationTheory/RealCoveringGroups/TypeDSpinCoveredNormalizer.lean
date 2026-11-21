import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualNormalizerMultiplicity

/-! # The actual compact normalizer in the split spin cover -/

noncomputable section

open RealCoveringGroup

namespace Langlands.RealCoveringGroups

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

variable {J G E L R : Type*} [Fintype J] [LinearOrder J]
  [Group G] [Group E] [Group L] [Group R]

local notation "M" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "J₀" => Function.Embedding.refl J
local notation "Nₘ" => orthogonalProductSplitNormalizer J₀
local notation "W" => evenSignedPermutation (ι := J)

local notation "Pre[" c "," h "]" => AlgebraicDoubleCover.preimage c h
local notation "Norm[" c "," a "," k "]" =>
  (Pre[c,k] ⊓ Subgroup.normalizer (Pre[c,a] : Set E) : Subgroup E)
local notation "Denom[" c "," a "," k "]" => Subgroup.subgroupOf Pre[c,a] Norm[c,a,k]
local notation "ProdNorm[" cl "," cr "]" =>
  Subgroup.comap
    (MonoidHom.prodMap (AlgebraicDoubleCover.proj cl) (AlgebraicDoubleCover.proj cr)) Nₘ
local notation "Weyl[" cl "," cr "]" => spinProductNormalizerWeylAction cl cr

private theorem typeDSpin_mem_coveredNormalizer_iff
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R)
    (e : L × R ≃* C.preimage K) (f : G →* Mˣ)
    (hmem : ∀ g : G, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices J₀)
    (hdir : ∀ t : J → ℝ, ∃ g : A,
      (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal J₀ t)
    (hK : ∀ g : L × R, (f (C.proj (e g).val) : M) =
      orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj) g))

    (x : Pre[C,K]) :
    (x.val : E) ∈ Subgroup.normalizer (Pre[C,A] : Set E) ↔ e.symm x ∈ ProdNorm[CL,CR] := by
  let F := f.comp C.proj
  have hA (z : E) : z ∈ Pre[C,A] ↔ (F z : M) ∈ orthogonalSplitCartanMatrices J₀ := hmem _
  have hD (t : J → ℝ) : ∃ z : Pre[C,A],
      (F z.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal J₀ t := by
    obtain ⟨g, hg⟩ := hdir t
    obtain ⟨z, hz⟩ := C.surjective g.val
    refine ⟨⟨z, ?_⟩, (congrArg (fun y : G ↦ (f y : M).toBlocks₁₂) hz).trans hg⟩
    change C.proj z ∈ A
    rw [hz]
    exact g.property
  have hₓ : (F x.val : M) = orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj) (e.symm x)) := by
    simpa only [F, MonoidHom.comp_apply, e.apply_symm_apply] using hK (e.symm x)
  exact mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer_of_preimage J₀ Pre[C,A] F hA hD x.val
    ((CL.proj.prodMap CR.proj) (e.symm x)) hₓ

/-- The product equivalence identifies the actual covering compact
normalizer with the inverse image of the paired matrix normalizer. -/
def typeDSpinCoveredNormalizerEquiv
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R)
    (e : L × R ≃* C.preimage K) (f : G →* Mˣ)
    (hmem : ∀ g : G, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices J₀)
    (hdir : ∀ t : J → ℝ, ∃ g : A,
      (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal J₀ t)
    (hK : ∀ g : L × R, (f (C.proj (e g).val) : M) =
      orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj) g))
 : Norm[C,A,K] ≃* ProdNorm[CL,CR] where
  toFun g := ⟨e.symm ⟨g.val, g.property.1⟩,
    (typeDSpin_mem_coveredNormalizer_iff C A K CL CR e f hmem hdir hK _).mp g.property.2⟩
  invFun g := ⟨(e g.val).val, (e g.val).property,
    (typeDSpin_mem_coveredNormalizer_iff C A K CL CR e f hmem hdir hK _).mpr
      (by simpa only [e.symm_apply_apply] using g.property)⟩
  left_inv g := by
    apply Subtype.ext
    change (e (e.symm ⟨g.val, g.property.1⟩)).val = g.val
    exact congrArg Subtype.val (e.apply_symm_apply ⟨g.val, g.property.1⟩)
  right_inv g := Subtype.ext (e.symm_apply_apply g.val)
  map_mul' x y := Subtype.ext (map_mul e.symm ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩)

local notation "Comp[" c "," a "," k "," cl "," cr "," e₀ "," f₀ "," hm "," hd "," hk "]" =>
  typeDSpinCoveredNormalizerEquiv c a k cl cr e₀ f₀ hm hd hk

/-- Under the normalizer comparison the actual compact Cartan is the
kernel of the signed quotient action. -/
theorem typeDSpinCoveredNormalizerEquiv_ker
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R)
    (e : L × R ≃* C.preimage K) (f : G →* Mˣ)
    (hmem : ∀ g : G, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices J₀)
    (hdir : ∀ t : J → ℝ, ∃ g : A,
      (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal J₀ t)
    (hK : ∀ g : L × R, (f (C.proj (e g).val) : M) =
      orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj) g))
 : ((Weyl[CL,CR]).comp (Comp[C,A,K,CL,CR,e,f,hmem,hdir,hK]).toMonoidHom).ker = Denom[C,A,K] := by
  ext g
  change Weyl[CL,CR] (Comp[C,A,K,CL,CR,e,f,hmem,hdir,hK] g) = 1 ↔ C.proj g.val ∈ A
  let t := (CL.proj.prodMap CR.proj).subgroupComap Nₘ (Comp[C,A,K,CL,CR,e,f,hmem,hdir,hK] g)
  change t ∈ (typeD_splitWeylAction (J := J)).ker ↔ C.proj g.val ∈ A
  rw [typeD_splitWeylAction_mem_ker_iff_cartan, hmem]
  have hₓ : (f (C.proj g.val) : M) = orthogonalProductBlockMatrix t.val := by
    change (f (C.proj g.val) : M) =
      orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj)
        (e.symm ⟨g.val, g.property.1⟩))
    simpa only [e.apply_symm_apply] using
      hK (e.symm ⟨g.val, g.property.1⟩)
  rw [hₓ]

/-- The actual compact Weyl quotient has the signed coordinate action on
both compact factors. -/
def typeDSpinCoveredWeylEquiv [Nonempty J]
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R)
    (e : L × R ≃* C.preimage K) (f : G →* Mˣ)
    (hmem : ∀ g : G, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices J₀)
    (hdir : ∀ t : J → ℝ, ∃ g : A,
      (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal J₀ t)
    (hK : ∀ g : L × R, (f (C.proj (e g).val) : M) =
      orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj) g))
 : (Norm[C,A,K] ⧸ Denom[C,A,K]) ≃* W :=
  let p₀ := (Weyl[CL,CR]).comp (Comp[C,A,K,CL,CR,e,f,hmem,hdir,hK]).toMonoidHom
  (QuotientGroup.quotientMulEquivOfEq
    (typeDSpinCoveredNormalizerEquiv_ker C A K CL CR e f hmem hdir hK).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p₀
      ((spinProductNormalizerWeylAction_surjective CL CR).comp (Comp[C,A,K,CL,CR,e,f,hmem,hdir,hK]).surjective))

theorem typeDSpinCoveredWeylEquiv_mk [Nonempty J]
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R)
    (e : L × R ≃* C.preimage K) (f : G →* Mˣ)
    (hmem : ∀ g : G, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices J₀)
    (hdir : ∀ t : J → ℝ, ∃ g : A,
      (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal J₀ t)
    (hK : ∀ g : L × R, (f (C.proj (e g).val) : M) =
      orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj) g))

    (g : Norm[C,A,K]) :
    typeDSpinCoveredWeylEquiv C A K CL CR e f hmem hdir hK (QuotientGroup.mk g) = Weyl[CL,CR] (Comp[C,A,K,CL,CR,e,f,hmem,hdir,hK] g) := by
  simp only [typeDSpinCoveredWeylEquiv, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

/-- The Cartan equivalence obtained by restricting the normalizer
comparison to the two denominators. -/
def typeDSpinCoveredCartanEquiv
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R)
    (e : L × R ≃* C.preimage K) (f : G →* Mˣ)
    (hmem : ∀ g : G, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices J₀)
    (hdir : ∀ t : J → ℝ, ∃ g : A,
      (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal J₀ t)
    (hK : ∀ g : L × R, (f (C.proj (e g).val) : M) =
      orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj) g))
 : (Pre[C,A] ⊓ Pre[C,K] : Subgroup E) ≃* (Weyl[CL,CR]).ker := by
  let q := Comp[C,A,K,CL,CR,e,f,hmem,hdir,hK]
  have hker := typeDSpinCoveredNormalizerEquiv_ker C A K CL CR e f hmem hdir hK
  let t : Denom[C,A,K] ≃* (Weyl[CL,CR]).ker :=
    { toFun := fun g ↦ ⟨q g.val, by
        have hg : g.val ∈ ((Weyl[CL,CR]).comp q.toMonoidHom).ker := by
          rw [hker]
          exact g.property
        exact hg⟩
      invFun := fun g ↦ ⟨q.symm g.val, by
        rw [← hker]
        change Weyl[CL,CR] (q (q.symm g.val)) = 1
        rw [q.apply_symm_apply]
        exact g.property⟩
      left_inv := fun x ↦ Subtype.ext (q.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (q.apply_symm_apply x.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul q x.val y.val) }
  exact (MulEquiv.subgroupCongr (inf_comm Pre[C,A] Pre[C,K])).trans
    ((normalizerCartanIntersectionEquiv Pre[C,A] Pre[C,K]).symm.trans t)

theorem typeDSpinCoveredCartanEquiv_compact
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R)
    (e : L × R ≃* C.preimage K) (f : G →* Mˣ)
    (hmem : ∀ g : G, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices J₀)
    (hdir : ∀ t : J → ℝ, ∃ g : A,
      (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal J₀ t)
    (hK : ∀ g : L × R, (f (C.proj (e g).val) : M) =
      orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj) g))

    (g : (Pre[C,A] ⊓ Pre[C,K] : Subgroup E)) :
    (typeDSpinCoveredCartanEquiv C A K CL CR e f hmem hdir hK g).val.val =
      e.symm (Subgroup.inclusion (inf_le_right : Pre[C,A] ⊓ Pre[C,K] ≤ Pre[C,K]) g) := rfl

end Langlands.RealCoveringGroups
