import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSignedWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalQuarterTurnWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSplitNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSplitNormalizer

/-! # Orthogonal compact quarter turns for a prescribed root base -/

noncomputable section

open Equiv Matrix RootPairing

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y)

/-- An isomorphism from the root Weyl group is determined by its values on
the simple reflections. -/
theorem weylMulEquiv_eq_of_simple_reflections [Fintype ι] [P.IsCrystallographic]
    [P.IsReduced] (b : P.Base) {W : Type*} [Group W]
    {f g : P.weylGroup ≃* W} (h : ∀ i : b.support, f (weylGroup.ofIdx P i) =
      g (weylGroup.ofIdx P i)) : f = g := by
  have he : f.toMonoidHom = g.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense (TauCeti.weylGroup_eq_closure_simple P b).symm
    rintro _ ⟨i, rfl⟩
    exact h i
  ext w
  exact DFunLike.congr_fun he w

variable {U V A J : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

private theorem planeRotation_neg (p : Fin 2 ⊕ U ≃ A) (t : ℝ) :
    typeACompactPlaneRotation p (-t) = (typeACompactPlaneRotation p t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← typeACompactPlaneRotation_add, neg_add_cancel, typeACompactPlaneRotation_zero]

private theorem pairedRotation_neg (p : Fin 2 ⊕ U ≃ A) (r : Fin 2 ⊕ V ≃ J)
    (d t : ℝ) :
    orthogonalPairedPlaneRotation p r d (-t) = (orthogonalPairedPlaneRotation p r d t)⁻¹ := by
  apply Prod.ext
  · exact planeRotation_neg p t
  · change typeACompactPlaneRotation r (d * -t) = (typeACompactPlaneRotation r (d * t))⁻¹
    rw [mul_neg, planeRotation_neg]

private theorem doubledRotation_neg (p : Fin 2 ⊕ U ≃ A) (t : ℝ) :
    orthogonalDoubledPlaneRotation (Q := J) p (-t) =
      (orthogonalDoubledPlaneRotation (Q := J) p t)⁻¹ := by
  apply Prod.ext
  · change typeACompactPlaneRotation p (2 * -t) = (typeACompactPlaneRotation p (2 * t))⁻¹
    rw [mul_neg, planeRotation_neg]
  · exact (inv_one : (1 : Matrix.specialOrthogonalGroup J ℝ)⁻¹ = 1).symm

private theorem quarterTurn_of_parameter_orientation
    {K W : Type*} [Group K] [Group W] (N : Subgroup K) (M : Subgroup N) [M.Normal]
    (q : N ⧸ M →* W) (w : W) (hw : w⁻¹ = w)
    (γ : ℝ → K) (hγ : γ (-(Real.pi / 2)) = (γ (Real.pi / 2))⁻¹)
    (u : N) (hu : u.val = γ (Real.pi / 2)) (hq : q (QuotientGroup.mk u) = w)
    (rev : Bool) :
    ∃ v : N, v.val = γ (if rev then -(Real.pi / 2) else Real.pi / 2) ∧
      q (QuotientGroup.mk v) = w := by
  cases rev
  · exact ⟨u, hu, hq⟩
  · refine ⟨u⁻¹, ?_, ?_⟩
    · simp only [Subgroup.coe_inv, if_true, hγ, hu]
    · change (q.comp (QuotientGroup.mk' M)) u⁻¹ = w
      rw [map_inv, show (q.comp (QuotientGroup.mk' M)) u = w from hq, hw]

section TypeB

variable {n : ℕ}
local notation "Jᵦ" => Fin (n + 1)
local notation "Aᵦ" => Unit ⊕ Jᵦ
local notation "eB" => (Function.Embedding.inr : Jᵦ ↪ Aᵦ)
local notation "Nᵦ" => orthogonalProductSplitNormalizer eB
set_option quotPrecheck false in
local notation "Mᵦ" => (orthogonalProductSplitWeylAction eB).ker
set_option quotPrecheck false in
local notation "qB" => (typeB_splitWeylEquiv (J := Jᵦ))

/-- On the ordered simple roots of the type B coordinate base, the
signed coordinate identification has the standard reflection values.

Blueprint: unitary_shimura.orthogonal_quarter_turn_weyl
-/
theorem signedPermutationWeylEquiv_of_rootSetB_simple
    [Finite ι] [P.IsRootSystem]
    (e : Module.Basis Jᵦ ℝ X) (hroots : Set.range P.root = Langlands.RootData.rootSetB e)
    (b : P.Base) (s : b.support ≃ Jᵦ)
    (hr : ∀ i : b.support, P.root i =
      if ((s i : Jᵦ) : ℕ) + 1 < n + 1 then e (s i) - e (Order.succ (s i)) else e (s i))
    (i : b.support) :
    signedPermutationWeylEquiv_of_rootSetB P e hroots (typeBStandardSimpleReflection n (s i)) =
      weylGroup.ofIdx P i := by
  classical
  by_cases h : s i = Fin.last n
  · rw [h, typeBStandardSimpleReflection_last]
    exact signedPermutationWeylEquiv_of_rootSetB_flip P e hroots i (Fin.last n)
      (by simpa [h] using hr i)
  · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr h
    have hlt : (j.castSucc : ℕ) + 1 < n + 1 := by
      simpa only [Fin.val_castSucc, Nat.add_lt_add_iff_right] using j.isLt
    rw [← hj, typeBStandardSimpleReflection_castSucc]
    exact signedPermutationWeylEquiv_of_rootSetB_swap P e hroots i j.castSucc j.succ
      (by simp [Fin.ext_iff]) (by simpa only [← hj, if_pos hlt, Fin.orderSucc_castSucc] using hr i)

set_option backward.isDefEq.respectTransparency false in
/-- A matched pair of plane rotations on consecutive type B coordinates
gives the corresponding simple reflection, for either overall orientation.

Blueprint: unitary_shimura.orthogonal_quarter_turn_weyl
-/
theorem exists_typeB_chain_quarter_weyl (q : ↥Nᵦ ⧸ Mᵦ ≃* P.weylGroup)
    (i : Fin n) (j : ι)
    (h : q ((qB).symm (typeBStandardSimpleReflection n i.castSucc)) = weylGroup.ofIdx P j)
    (p : Fin 2 ⊕ U ≃ Aᵦ) (r : Fin 2 ⊕ V ≃ Jᵦ)
    (hp₀ : p (.inl 0) = eB i.castSucc) (hp₁ : p (.inl 1) = eB i.succ)
    (hr₀ : r (.inl 0) = i.castSucc) (hr₁ : r (.inl 1) = i.succ) (rev : Bool) :
    ∃ v : Nᵦ, v.val = orthogonalPairedPlaneRotation p r 1
        (if rev then -(Real.pi / 2) else Real.pi / 2) ∧
      q (QuotientGroup.mk v) = weylGroup.ofIdx P j := by
  obtain ⟨u, hu, hw⟩ := exists_orthogonalPairedPlaneRotation_quarter_weyl eB p r
    (hp₀.trans (congrArg eB hr₀).symm) (hp₁.trans (congrArg eB hr₁).symm) false
  have hq : qB (QuotientGroup.mk u) = typeBStandardSimpleReflection n i.castSucc := by
    change orthogonalProductSplitWeylAction eB u = _
    simpa only [Bool.false_eq_true, if_false, hr₀, hr₁, typeBStandardSimpleReflection_castSucc]
      using hw
  exact quarterTurn_of_parameter_orientation Nᵦ Mᵦ q.toMonoidHom _
    (weylGroup.ofIdx_inv_eq P j) _ (pairedRotation_neg p r 1 _) u (by simpa using hu)
    (by rw [← hq, MulEquiv.symm_apply_apply] at h; exact h) rev

omit [Fintype V] [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
/-- The doubled rotation in the extra positive direction and the last
shared direction gives the last type B simple reflection.

Blueprint: unitary_shimura.orthogonal_quarter_turn_weyl
-/
theorem exists_typeB_short_quarter_weyl (q : ↥Nᵦ ⧸ Mᵦ ≃* P.weylGroup) (j : ι)
    (h : q ((qB).symm (typeBStandardSimpleReflection n (Fin.last n))) = weylGroup.ofIdx P j)
    (p : Fin 2 ⊕ U ≃ Aᵦ)
    (hp₀ : p (.inl 0) = Sum.inl ()) (hp₁ : p (.inl 1) = eB (Fin.last n)) (rev : Bool) :
    ∃ v : Nᵦ, v.val = orthogonalDoubledPlaneRotation (Q := Jᵦ) p
        (if rev then -(Real.pi / 2) else Real.pi / 2) ∧
      q (QuotientGroup.mk v) = weylGroup.ofIdx P j := by
  have h₀ : p (.inl 0) ∉ Set.range eB := by
    rw [hp₀]
    rintro ⟨k, hk⟩
    change Sum.inr k = Sum.inl () at hk
    cases hk
  obtain ⟨u, hu, hw⟩ := exists_orthogonalDoubledPlaneRotation_quarter_weyl eB p _ hp₁ h₀
  have hq : qB (QuotientGroup.mk u) = typeBStandardSimpleReflection n (Fin.last n) := by
    change orthogonalProductSplitWeylAction eB u = _
    rw [hw, typeBStandardSimpleReflection_last]
  exact quarterTurn_of_parameter_orientation Nᵦ Mᵦ q.toMonoidHom _
    (weylGroup.ofIdx_inv_eq P j) _ (doubledRotation_neg p _) u hu
    (by rw [← hq, MulEquiv.symm_apply_apply] at h; exact h) rev

end TypeB

section TypeD

variable {n : ℕ}
local notation "Jᵈ" => Fin (n + 2)
set_option quotPrecheck false in
local notation "eD" => (Function.Embedding.refl Jᵈ)
local notation "Nᵈ" => orthogonalProductSplitNormalizer eD
set_option quotPrecheck false in
local notation "Mᵈ" => (typeD_splitWeylAction (J := Jᵈ)).ker
set_option quotPrecheck false in
local notation "qD" => (typeD_splitWeylEquiv (J := Jᵈ))

set_option backward.isDefEq.respectTransparency false in
/-- A paired rotation on a type D chain plane gives an ordinary simple
reflection. The last paired plane with opposite orientations gives the
fork reflection.

Blueprint: unitary_shimura.orthogonal_quarter_turn_weyl
-/
theorem exists_typeD_paired_quarter_weyl (q : ↥Nᵈ ⧸ Mᵈ ≃* P.weylGroup)
    (i : Fin (n + 1)) (fork : Bool) (hf : fork = true → i = Fin.last n)
    (j : ι)
    (h : q ((qD).symm (typeDStandardSimpleReflection n
      (if fork then Fin.last (n + 1) else i.castSucc))) = weylGroup.ofIdx P j)
    (p : Fin 2 ⊕ U ≃ Jᵈ) (r : Fin 2 ⊕ V ≃ Jᵈ)
    (hp₀ : p (.inl 0) = i.castSucc) (hp₁ : p (.inl 1) = i.succ)
    (hr₀ : r (.inl 0) = i.castSucc) (hr₁ : r (.inl 1) = i.succ) (rev : Bool) :
    ∃ v : Nᵈ, v.val = orthogonalPairedPlaneRotation p r (if fork then -1 else 1)
        (if rev then -(Real.pi / 2) else Real.pi / 2) ∧
      q (QuotientGroup.mk v) = weylGroup.ofIdx P j := by
  obtain ⟨u, hu, hw⟩ := exists_orthogonalPairedPlaneRotation_quarter_weyl eD p r
    (hp₀.trans hr₀.symm) (hp₁.trans hr₁.symm) fork
  have hq : qD (QuotientGroup.mk u) = typeDStandardSimpleReflection n
      (if fork then Fin.last (n + 1) else i.castSucc) := by
    apply Subtype.ext
    change orthogonalProductSplitWeylAction eD u = _
    rw [hw, hr₀, hr₁]
    cases fork
    · simpa only [Bool.false_eq_true, if_false] using (typeDStandardSimpleReflection_castSucc n i).symm
    · obtain rfl := hf rfl
      change (⟨(fun k ↦ if k = (Fin.last n).castSucc ∨ k = (Fin.last n).succ then -1 else 1),
        Equiv.swap (Fin.last n).castSucc (Fin.last n).succ⟩ : SignedPermutation Jᵈ) =
        (typeDStandardSimpleReflection n (Fin.last (n + 1))).val
      rw [typeDStandardSimpleReflection_last, Fin.succ_last]
      apply SemidirectProduct.ext
      · funext k
        have hne : (Fin.last n).castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
        by_cases h₀ : k = (Fin.last n).castSucc
        · subst k
          simp [hne]
        · by_cases h₁ : k = Fin.last (n + 1)
          · subst k
            simp [hne.symm]
          · simp [h₀, h₁]
      · rfl
  exact quarterTurn_of_parameter_orientation Nᵈ Mᵈ q.toMonoidHom _
    (weylGroup.ofIdx_inv_eq P j) _ (pairedRotation_neg p r _ _) u hu
    (by rw [← hq, MulEquiv.symm_apply_apply] at h; exact h) rev

end TypeD

end Langlands.RealCoveringGroups
