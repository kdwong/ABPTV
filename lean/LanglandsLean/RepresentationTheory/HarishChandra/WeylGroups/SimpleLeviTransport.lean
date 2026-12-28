import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.DominantShortest

/-! # Simple roots on a singular face -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] (b : P.Base)

set_option maxHeartbeats 810000 in
/-- A minimal translate into the dominant chamber sends the simple
zero roots of the original chamber to simple roots.

Blueprint: unitary_shimura.simple_levi_transport
-/
theorem transports_simple_zero (y : X) (w : P.weylGroup)
    (hd : ∀ j : b.support, 0 ≤ P.toLinearMap (w • y) (P.coroot j))
    (hs : ∀ i, b.IsPos i → (¬ b.IsPos (P.weylGroupToPerm w i) ↔ P.toLinearMap y (P.coroot i) < 0))
    {i : ι} (hi : i ∈ b.support) (hz : P.toLinearMap y (P.coroot i) = 0) :
    P.weylGroupToPerm w i ∈ b.support := by
  let := P.indexNeg
  have hp (v : X) (j : ι) : P.toLinearMap (w • v) (P.coroot (P.weylGroupToPerm w j)) =
      P.toLinearMap v (P.coroot j) := P.coroot'_weylGroupToPerm_smul w j v
  have hinv (j) (hj : b.IsPos (P.weylGroupToPerm w j))
      (he : P.toLinearMap y (P.coroot j) = 0) : b.IsPos j := by
    by_contra hn
    have hm := (hs (-j) ((Base.IsPos.neg_iff_not b _).mpr hn)).mp (by
      rw [P.weylGroupToPerm_neg,Base.IsPos.neg_iff_not]
      exact not_not.mpr hj)
    rw [show P.coroot (-j) = -P.coroot j from
      (P.coroot_reflectionPerm j j).trans (P.coreflection_apply_self j),map_neg,he,neg_zero] at hm
    exact lt_irrefl _ hm
  have hi' : b.flip.IsPos (P.weylGroupToPerm w i) := by
    rw [Base.isPos_flip_iff]
    by_contra h
    exact hz.not_lt ((hs i (b.isPos_of_mem_support hi)).mp h)
  by_contra hn
  obtain ⟨j,hj,k,hk,he⟩ := exists_isPos_root_eq_add_of_notMem_support hi'
    (by rwa [Base.flip_support])
  obtain ⟨j,rfl⟩ := (P.weylGroupToPerm w).surjective j
  obtain ⟨k,rfl⟩ := (P.weylGroupToPerm w).surjective k
  change P.coroot (P.weylGroupToPerm w i) =
    P.coroot (P.weylGroupToPerm w k) + P.coroot (P.weylGroupToPerm w j) at he
  have hsum (z : X) : P.toLinearMap z (P.coroot i) =
      P.toLinearMap z (P.coroot k) + P.toLinearMap z (P.coroot j) := by
    rw [← hp z i,he,map_add,hp,hp]
  rw [Base.flip_support] at hj
  rw [Base.isPos_flip_iff] at hk
  have hj' := b.isPos_of_mem_support hj
  have h₁ := nonneg_coroot_pairing_of_positive P b _ hd hk
  have h₂ := nonneg_coroot_pairing_of_positive P b _ hd hj'
  rw [hp] at h₁ h₂
  have h₃ := (hsum y).symm.trans hz
  have h₄ := (add_eq_zero_iff_of_nonneg h₁ h₂).mp h₃
  apply root_ne_add_of_mem_support (b := b.flip) (by rwa [Base.flip_support] : i ∈ b.flip.support)
    ((Base.isPos_flip_iff _ _ _).mpr (hinv k hk h₄.1))
    ((Base.isPos_flip_iff _ _ _).mpr (hinv j hj' h₄.2))
  change P.coroot i = P.coroot k + P.coroot j
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun f ↦ ?_)
  obtain ⟨z,rfl⟩ := P.toPerfPair.surjective f
  rw [map_sub,map_add,sub_eq_zero]
  exact hsum z

end Langlands.RealCoveringGroups.StandardIntegral
