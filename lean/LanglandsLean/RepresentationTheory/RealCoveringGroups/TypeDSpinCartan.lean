import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinProductCartanTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductCartanKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups

/-! # The compact split Cartan in the product of the definite spin groups -/

noncomputable section

open RealCoveringGroup

namespace Langlands.RealCoveringGroups

set_option Elab.async false
set_option autoImplicit false

variable {J L R : Type*} [Fintype J] [LinearOrder J] [Group L] [Group R]

local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "Nₘ" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
local notation "W" => evenSignedPermutation (ι := J)
local notation "Dₘ" => MonoidHom.range (diagonalSignsToSpecialOrthogonal (ι := J))

/-- The signed Weyl action on the inverse image of the compact matrix
normalizer, given by the common permutation and the product of the column
signs. -/
def spinProductNormalizerWeylAction
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R) :
    Subgroup.comap (MonoidHom.prodMap CL.proj CR.proj) Nₘ →* W :=
  MonoidHom.comp (typeD_splitWeylAction (J := J))
    (MonoidHom.subgroupComap (MonoidHom.prodMap CL.proj CR.proj) Nₘ)

local notation "Proj[" c₁ "," c₂ "]" =>
  MonoidHom.prodMap (AlgebraicDoubleCover.proj c₁) (AlgebraicDoubleCover.proj c₂)
local notation "Norm[" c₁ "," c₂ "]" => Subgroup.comap (Proj[c₁,c₂]) Nₘ
local notation "Cart[" c "]" => AlgebraicDoubleCover.preimage c Dₘ
local notation "Cover[" c "]" => preimageCover c Dₘ
local notation "Weyl[" c₁ "," c₂ "]" => spinProductNormalizerWeylAction c₁ c₂
local notation "Denom[" c₁ "," c₂ "]" => MonoidHom.ker (Weyl[c₁,c₂])

theorem spinProductNormalizerWeylAction_surjective [Nonempty J]
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R) :
    Function.Surjective (spinProductNormalizerWeylAction (J := J) CL CR) := by
  intro v
  obtain ⟨a, rfl⟩ := typeD_splitWeylAction_surjective (J := J) v
  obtain ⟨x, hx⟩ := CL.surjective a.val.1
  obtain ⟨y, hy⟩ := CR.surjective a.val.2
  have hp : Proj[CL,CR] (x, y) = a.val := Prod.ext hx hy
  let b : Norm[CL,CR] := ⟨(x, y), by change Proj[CL,CR] (x, y) ∈ Nₘ; rw [hp]; exact a.property⟩
  exact ⟨b, congrArg (typeD_splitWeylAction (J := J)) (Subtype.ext hp)⟩

private theorem spinNormalizingPair_mem_cartan
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R) (g : Norm[CL,CR]) :
    g ∈ Denom[CL,CR] ↔ CL.proj g.val.1 = CR.proj g.val.2 ∧ CL.proj g.val.1 ∈ Dₘ := by
  let a := MonoidHom.subgroupComap Proj[CL,CR] Nₘ g
  change a ∈ (typeD_splitWeylAction (J := J)).ker ↔ _
  rw [typeD_splitWeylAction_mem_ker_iff_cartan,
    orthogonalProductBlockMatrix_mem_splitCartanMatrices_iff]
  have hext (c : J → ℝ) :
      Function.extend (Function.Embedding.refl J) c (fun _ ↦ 1) = c := by
    change Function.extend id c (fun _ ↦ 1) = c
    exact Function.extend_id c _
  constructor
  · rintro ⟨c, hc, hL, hR⟩
    have hLc : (CL.proj g.val.1).val = Matrix.diagonal c := by
      change (CL.proj g.val.1).val = Matrix.diagonal _ at hL
      rwa [hext] at hL
    have hp : CL.proj g.val.1 = CR.proj g.val.2 := Subtype.ext (hLc.trans hR.symm)
    refine ⟨hp, (mem_diagonalSignsToSpecialOrthogonal_range_iff _).mpr ?_⟩
    intro a _ _
    rw [hLc]
    change Matrix.diagonal c * Matrix.diagonal a = Matrix.diagonal a * Matrix.diagonal c
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    exact mul_comm (c j) (a j)
  · rintro ⟨hp, hD⟩
    obtain ⟨d, hd⟩ := hD
    let c (j : J) : ℝ := ((d.val j : ℤ) : ℝ)
    have hL : (CL.proj g.val.1).val = Matrix.diagonal c := by
      rw [← hd]
      rfl
    refine ⟨c, fun j ↦ ?_, ?_, ?_⟩
    · rcases Int.units_eq_one_or (d.val j) with H | H <;> norm_num [c, H]
    · rw [hext]
      exact hL
    · exact congrArg Subtype.val hp.symm |>.trans hL

private theorem paired_sign_mem_normalizer
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R)
    (x : Cart[CL]) (y : Cart[CR])
    (h : CL.proj x.val = CR.proj y.val) : (x.val, y.val) ∈ Norm[CL,CR] := by
  have hx₀ : CL.proj x.val ∈ Dₘ := x.property
  obtain ⟨d, hd⟩ := hx₀
  have hx (i j : J) : (CL.proj x.val).val i j =
      if i = j then ((d.val j : ℤ) : ℝ) else 0 := by
    rw [← hd]
    change (Matrix.diagonal (fun k ↦ ((d.val k : ℤ) : ℝ))) i j = _
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
  change Proj[CL,CR] (x.val, y.val) ∈ Nₘ
  exact (orthogonalProduct_mem_splitNormalizer_iff (Function.Embedding.refl J) _).mpr
    ⟨1, d.val, d.val, hx, fun i j ↦ by
      change (CR.proj y.val).val i j = if i = j then ((d.val j : ℤ) : ℝ) else 0
      rw [← h]
      exact hx i j⟩

set_option backward.isDefEq.respectTransparency false in
/-- The Weyl kernel in the covered compact normalizer is the fibre product
of the two genuine spin Cartans over the same determinant-one sign subgroup. -/
def spinProductNormalizerCartanEquiv
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R) :
    Denom[CL,CR] ≃* DoubleCoverDifference.fiberProduct Cover[CL] Cover[CR] where
  toFun g :=
    let h := (spinNormalizingPair_mem_cartan CL CR g.val).mp g.property
    ⟨(⟨g.val.val.1, h.2⟩, ⟨g.val.val.2, by
      change CR.proj g.val.val.2 ∈ Dₘ
      exact h.1 ▸ h.2⟩),
      (DoubleCoverDifference.mem_fiberProduct Cover[CL] Cover[CR] _).mpr (Subtype.ext h.1)⟩
  invFun x := by
    have he : CL.proj x.val.1.val = CR.proj x.val.2.val :=
      congrArg Subtype.val ((DoubleCoverDifference.mem_fiberProduct Cover[CL] Cover[CR] _).mp x.property)
    let g : Norm[CL,CR] := ⟨(x.val.1.val, x.val.2.val), paired_sign_mem_normalizer CL CR _ _ he⟩
    exact ⟨g, (spinNormalizingPair_mem_cartan CL CR g).mpr ⟨he, x.val.1.property⟩⟩
  left_inv g := Subtype.ext (Subtype.ext rfl)
  right_inv x := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
  map_mul' x y := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

private theorem finite_spinCartanProjection_ker {H : Type*} [Group H]
    (C : AlgebraicDoubleCover SO H) : Finite C.proj.ker := by
  refine Finite.of_injective
    (fun x : C.proj.ker ↦ (⟨x.val, (C.kernel_iff _).mp x.property⟩ : ({1,C.z} : Set H))) ?_
  intro x y h
  exact Subtype.ext (congrArg (fun z : ({1,C.z} : Set H) ↦ z.val) h)

/-- The compact split Cartan of the covered product is finite. -/
theorem finite_spinProductNormalizerCartan
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R) : Finite Denom[CL,CR] := by
  letI : Finite ℤˣ := Finite.of_surjective (fun b : Bool ↦ if b then -1 else 1) (by
    intro t
    rcases Int.units_eq_one_or t with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩)
  letI : Finite Dₘ := Finite.of_surjective _ (diagonalSignsToSpecialOrthogonal (ι := J)).rangeRestrict_surjective
  letI : Finite CL.proj.ker := finite_spinCartanProjection_ker CL
  letI : Finite CR.proj.ker := finite_spinCartanProjection_ker CR
  letI : Finite Cart[CL] := finite_comap_of_finite_ker CL.proj Dₘ
  letI : Finite Cart[CR] := finite_comap_of_finite_ker CR.proj Dₘ
  exact Finite.of_injective _ (spinProductNormalizerCartanEquiv CL CR).injective

/-- The two factor projections exhaust the genuine irreducible classes of
the compact split Cartan. The diagonal scalar is the covering involution. -/
theorem spinProductNormalizerCartan_genuine_factor
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (δ : Representation ℂ Denom[CL,CR] V) (hi : Representation.IsIrreducible δ)
    (hδ : δ ((spinProductNormalizerCartanEquiv CL CR).symm
      (DoubleCoverDifference.diagonalInvolution Cover[CL] Cover[CR])) = -1) :
    (∃ σ : Representation ℂ Cart[CL] V, Representation.IsIrreducible σ ∧ (Cover[CL]).IsGenuine σ ∧
      σ.comp ((spinCartanFst Cover[CL] Cover[CR]).comp
        (spinProductNormalizerCartanEquiv CL CR).toMonoidHom) = δ) ∨
    (∃ σ : Representation ℂ Cart[CR] V, Representation.IsIrreducible σ ∧ (Cover[CR]).IsGenuine σ ∧
      σ.comp ((spinCartanSnd Cover[CL] Cover[CR]).comp
        (spinProductNormalizerCartanEquiv CL CR).toMonoidHom) = δ) := by
  let e := spinProductNormalizerCartanEquiv CL CR
  let τ := δ.comp e.symm.toMonoidHom
  have ht : Representation.IsIrreducible τ :=
    (irreducible_comp_surjective_iff _ e.symm.surjective δ).mpr hi
  rcases spinCartan_genuine_irreducible_factor Cover[CL] Cover[CR] τ ht hδ with
    ⟨⟨σ, hσ, hz, he⟩, _⟩ | ⟨⟨σ, hσ, hz, he⟩, _⟩
  · refine Or.inl ⟨σ, hσ, ?_, ?_⟩
    · intro v
      rw [hz, LinearMap.neg_apply, Module.End.one_apply]
    · ext g v
      simpa only [τ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] using
        DFunLike.congr_fun (DFunLike.congr_fun he (e g)) v
  · refine Or.inr ⟨σ, hσ, ?_, ?_⟩
    · intro v
      rw [hz, LinearMap.neg_apply, Module.End.one_apply]
    · ext g v
      simpa only [τ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] using
        DFunLike.congr_fun (DFunLike.congr_fun he (e g)) v

set_option maxHeartbeats 1200000 in
private theorem spinProductNormalizer_swap_mem
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R)
    (g : L × R) (hg : g ∈ Norm[CL,CR]) :
    (g.2, g.1) ∈ Norm[CR,CL] := by
  have h : Proj[CL,CR] g ∈ Nₘ := hg
  obtain ⟨σ, d, c, hL, hR⟩ :=
    (orthogonalProduct_mem_splitNormalizer_iff (Function.Embedding.refl J) (Proj[CL,CR] g)).mp h
  change Proj[CR,CL] (g.2, g.1) ∈ Nₘ
  exact (orthogonalProduct_mem_splitNormalizer_iff (Function.Embedding.refl J) _).mpr ⟨σ, c, d, hR, hL⟩

/-- Exchanging the two compact factors exchanges the covered normalizers. -/
def spinProductNormalizerSwap
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R) : Norm[CL,CR] ≃* Norm[CR,CL] where
  toFun g := ⟨(g.val.2, g.val.1), spinProductNormalizer_swap_mem CL CR g.val g.property⟩
  invFun g := ⟨(g.val.2, g.val.1), spinProductNormalizer_swap_mem CR CL g.val g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

set_option maxHeartbeats 1200000 in
/-- Exchanging the factors preserves the Weyl class, since it exchanges
the two signs whose product occurs in each Weyl column. -/
theorem spinProductNormalizerSwap_weyl
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R) (g : Norm[CL,CR]) :
    spinProductNormalizerWeylAction CR CL (spinProductNormalizerSwap CL CR g) = Weyl[CL,CR] g := by
  let m := MonoidHom.subgroupComap Proj[CL,CR] Nₘ g
  let m' := MonoidHom.subgroupComap (Proj[CR,CL]) Nₘ (spinProductNormalizerSwap CL CR g)
  obtain ⟨σ, d, c, hL, hR⟩ := (orthogonalProduct_mem_splitNormalizer_iff _ _).mp m.property
  apply Subtype.ext
  change orthogonalProductSplitWeylAction (Function.Embedding.refl J) m' =
    orthogonalProductSplitWeylAction (Function.Embedding.refl J) m
  rw [orthogonalProductSplitWeylAction_eq_of_signedColumns _ m' σ c d hR hL,
    orthogonalProductSplitWeylAction_eq_of_signedColumns _ m σ d c hL hR]
  congr 1
  funext j
  exact mul_comm _ _

/-- The factor exchange takes one actual Cartan denominator to the other. -/
def spinProductNormalizerCartanSwap
    (CL : AlgebraicDoubleCover SO L) (CR : AlgebraicDoubleCover SO R) :
    Denom[CL,CR] ≃* (spinProductNormalizerWeylAction CR CL).ker where
  toFun g := ⟨spinProductNormalizerSwap CL CR g.val,
    (spinProductNormalizerSwap_weyl CL CR g.val).trans g.property⟩
  invFun g := ⟨(spinProductNormalizerSwap CL CR).symm g.val, by
    change Weyl[CL,CR] ((spinProductNormalizerSwap CL CR).symm g.val) = 1
    rw [← spinProductNormalizerSwap_weyl CL CR, MulEquiv.apply_symm_apply]
    exact g.property⟩
  left_inv g := Subtype.ext ((spinProductNormalizerSwap CL CR).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((spinProductNormalizerSwap CL CR).apply_symm_apply g.val)
  map_mul' x y := Subtype.ext (map_mul (spinProductNormalizerSwap CL CR) x.val y.val)

end Langlands.RealCoveringGroups
