import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.OppositeChambers

/-! # Opposition on the simple roots of the inducing Levi -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] {b : P.Base} {J : Set ι} {ξ : X}

set_option maxHeartbeats 1600000 in
/-- The negative of the longest stabilizer element permutes the simple Levi roots.

Blueprint: unitary_shimura.levi_opposition
-/
theorem levi_opposition (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ)) :
    ∃ w : P.weylGroup, w ∈ MulAction.stabilizer P.weylGroup ξ ∧
      (∀ v ∈ MulAction.stabilizer P.weylGroup ξ,
        (inversions P b v).ncard ≤ (inversions P b w).ncard) ∧ w * w = 1 ∧
      ∃ π : _root_.Equiv.Perm J, Function.Involutive π ∧
        ∀ i : J, w • P.root i = -P.root (π i) := by
  let := P.indexNeg
  have hd (j : b.support) := hξ.simple j j.property
  obtain ⟨w,hw,hm,hf⟩ := exists_longest_levi_weyl_element P b ξ hd
  have h₂ := longest_levi_square_eq_one P b ξ hd w hw hf
  let p := fun i ↦ -(P.weylGroupToPerm w i)
  have hr (i) : P.root (p i) = -(w • P.root i) := by
    rw [P.weylGroup_apply_root]
    exact (P.root_reflectionPerm _ _).trans (P.reflection_apply_self _)
  have hc (z : X) (i : ι) : P.toLinearMap (w • z) (P.coroot (p i)) =
      -P.toLinearMap z (P.coroot i) := by
    have h := P.coroot'_weylGroupToPerm_smul w i z
    rw [show P.coroot (p i) = -P.coroot (P.weylGroupToPerm w i) from
      (P.coroot_reflectionPerm _ _).trans (P.coreflection_apply_self _),map_neg]
    exact congrArg Neg.neg h
  have hp (i) : p (p i) = i := by
    apply P.root.injective
    rw [hr,hr,smul_neg,neg_neg,← mul_smul,h₂,one_smul]
  have hv (i) (hi : b.IsPos i) (hz : P.toLinearMap ξ (P.coroot i) = 0) :
      b.IsPos (p i) ∧ P.toLinearMap ξ (P.coroot (p i)) = 0 := by
    refine ⟨(Base.IsPos.neg_iff_not b _).mpr ((hf i hi).mpr hz),?_⟩
    have h := hc ξ i
    rwa [MulAction.mem_stabilizer_iff.mp hw,hz,neg_zero] at h
  have hs (i) (hi : i ∈ J) : p i ∈ J := by
    obtain ⟨hy,hz⟩ := hv i (b.isPos_of_mem_support (hξ.1 hi)) (hξ.2.1 i hi)
    suffices ht : p i ∈ b.support by
      exact by_contra fun h ↦ hz.not_gt (hξ.2.2 _ ht h)
    by_contra hn
    have hy' : b.flip.IsPos (p i) := (Base.isPos_flip_iff _ _ _).mpr hy
    obtain ⟨j,hj,k,hk,he⟩ := exists_isPos_root_eq_add_of_notMem_support hy'
      (by rwa [Base.flip_support])
    change P.coroot (p i) = P.coroot k + P.coroot j at he
    rw [Base.flip_support] at hj
    rw [Base.isPos_flip_iff] at hk
    have hj' := b.isPos_of_mem_support hj
    rw [he,map_add] at hz
    obtain ⟨hk₀,hj₀⟩ := (add_eq_zero_iff_of_nonneg
      (nonneg_coroot_pairing_of_positive P b ξ hd hk)
      (nonneg_coroot_pairing_of_positive P b ξ hd hj')).mp hz
    apply root_ne_add_of_mem_support (b := b.flip) (show i ∈ b.flip.support by
      rw [Base.flip_support]; exact hξ.1 hi)
      ((Base.isPos_flip_iff _ _ _).mpr (hv k hk hk₀).1)
      ((Base.isPos_flip_iff _ _ _).mpr (hv j hj' hj₀).1)
    change P.coroot i = P.coroot (p k) + P.coroot (p j)
    refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun f ↦ ?_)
    obtain ⟨z,rfl⟩ := P.toPerfPair.surjective f
    rw [map_sub,map_add,sub_eq_zero]
    change P.toLinearMap z (P.coroot i) = P.toLinearMap z (P.coroot (p k)) +
      P.toLinearMap z (P.coroot (p j))
    have hc' (j) := hc (w • z) j
    simp only [← mul_smul,h₂,one_smul] at hc'
    have hpi := hc' (p i)
    rw [hp,he,map_add,neg_add] at hpi
    rw [hc',hc']
    exact hpi
  let q : J → J := fun i ↦ ⟨p i,hs _ i.property⟩
  have hq : Function.Involutive q := fun i ↦ Subtype.ext (hp i)
  exact ⟨w,hw,hm,h₂,⟨q,q,hq,hq⟩,hq,fun i ↦ by
    change w • P.root i = -P.root (p i)
    rw [hr,neg_neg]⟩

end Langlands.RealCoveringGroups.StandardIntegral
