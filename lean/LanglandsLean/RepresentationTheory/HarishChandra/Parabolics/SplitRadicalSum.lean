import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SplitRadicalReflection

/-! # The split centralizer and the two minimal radicals -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet HarishChandra.Parabolic

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  (S : SplitCartan P Δ Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2400000 in
/-- The two Iwasawa sums imply the full restricted decomposition.

Blueprint: unitary_shimura.split_radical_sum
-/
theorem SplitCartan.radical_sum [HasCentralRadical ℂ g] (N M : Set g)
    (roots : ∀ Y ∈ N, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (neg : ∀ Y ∈ M, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = -((c * x (R.root h) : ℝ) : ℂ) • Y)
    (hs : Submodule.span ℂ N ⊔ Submodule.span ℂ (Set.range S.A) ⊔
      LinearMap.range P.embedding.toLinearMap = ⊤)
    (hs' : Submodule.span ℂ M ⊔ Submodule.span ℂ (Set.range S.A) ⊔
      LinearMap.range P.embedding.toLinearMap = ⊤)
    (hd : ∀ y, S.A y ∈ derivedSeries ℂ g 1) :
    Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
      (⨅ y, LinearMap.ker (ad ℂ g (S.A y))) = ⊤ := by
  obtain ⟨θ,_,hk,hp,hθ⟩ := S.reversing_split N roots hs hd
  have hm := S.reflect_radical N M roots neg hs' θ hk hθ
  let L := Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
    (⨅ y, LinearMap.ker (ad ℂ g (S.A y)))
  let A := Submodule.span ℂ (Set.range S.A)
  have ha : A ≤ ⨅ y, LinearMap.ker (ad ℂ g (S.A y)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z,rfl⟩
    exact (Submodule.mem_iInf _).mpr fun y ↦ S.abelian _ (S.split y) _ (S.split z)
  have hpa : A ≤ S.p ⊓ (derivedSeries ℂ g 1).toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z,rfl⟩
    exact ⟨S.sub (S.split z),hd z⟩
  have hN : Submodule.span ℂ N ≤ L := le_sup_left.trans le_sup_left
  have hM : Submodule.span ℂ M ≤ L := le_sup_right.trans le_sup_left
  have hA : A ≤ L := ha.trans le_sup_right
  have hu (V : g) : V ∈ Submodule.span ℂ N ⊔ A ⊔ LinearMap.range P.embedding.toLinearMap := by
    unfold A
    rw [hs]
    exact Submodule.mem_top
  have ht (V : g) : V - θ V ∈ L := by
    obtain ⟨W,hW,k,hK,rfl⟩ := Submodule.mem_sup.mp (hu V)
    obtain ⟨X,hX,Y,hY,rfl⟩ := Submodule.mem_sup.mp hW
    rw [map_add,hk k hK,add_sub_add_right_eq_sub,map_add,hp Y (hpa hY)]
    exact L.sub_mem (L.add_mem (hN hX) (hA hY)) (L.add_mem (hM (hm hX)) (L.neg_mem (hA hY)))
  have hbr (x V) : ⁅S.A x,V⁆ ∈ L := by
    have hst : Submodule.span ℂ N ≤ L.comap (ad ℂ g (S.A x)) := by
      refine Submodule.span_le.mpr fun Y hy ↦ ?_
      obtain ⟨i,c,_,_,he⟩ := roots Y hy
      change ⁅S.A x,Y⁆ ∈ L
      rw [he]
      exact L.smul_mem _ (hN (Submodule.subset_span hy))
    obtain ⟨W,hW,k,hK,rfl⟩ := Submodule.mem_sup.mp (hu V)
    obtain ⟨X,hX,Y,hY,rfl⟩ := Submodule.mem_sup.mp hW
    have hz : ⁅S.A x,Y⁆ = 0 := (Submodule.mem_iInf _).mp (ha hY) x
    rw [lie_add,lie_add,hz,add_zero]
    refine L.add_mem (hst hX) ?_
    have hv := L.smul_mem (2 : ℂ)⁻¹ (ht ⁅S.A x,k⁆)
    rw [hθ,hk k hK,sub_neg_eq_add,← two_smul ℂ,inv_smul_smul₀ two_ne_zero] at hv
    exact hv
  apply top_unique
  rw [← S.spans]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  by_cases h : ∀ y, S.β y j = 0
  · refine Submodule.mem_sup_right ((Submodule.mem_iInf _).mpr fun y ↦ ?_)
    change ⁅S.A y,S.f j⁆ = 0
    rw [S.weights,h,zero_smul]
  obtain ⟨y,hy⟩ := not_forall.mp h
  have hh := L.smul_mem (S.β y j)⁻¹ (hbr y (S.f j))
  rw [S.weights,inv_smul_smul₀ hy] at hh
  exact hh

end Langlands.RealCoveringGroups.StandardIntegral
