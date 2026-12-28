import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactTests
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.FiltrationAbsorption
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.MomentVanishing

/-! # Nonvanishing of minimal coinvariants by a polynomial argument -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {u : Type*} [LieRing u] [LieAlgebra ℂ u] {i : u →ₗ⁅ℂ⁆ g}

set_option maxHeartbeats 950000 in
/-- A good filtration and opposite integral weights whose sums are compact
give a nonzero ordinary quotient for every nonzero module of the pair.

Blueprint: harish_chandra.nonzero_coinvariants
-/
theorem HasGoodFiltration.nonzero_coinvariants [Nontrivial V]
    (h : HasGoodFiltration σ i) (hr : IsGKModule P ρ σ)
    (H : g) (S : Set g) (hs : Set.range i ⊆ Submodule.span ℂ S)
    (hp : ∀ X ∈ S, ∃ (Y : g) (Z : P.group.Lie) (n : ℕ), 0 < n ∧ X + Y = P.embedding Z ∧
      ⁅H,X⁆ = (n : ℂ) • X ∧ ⁅Y,H⁆ = (n : ℂ) • Y) :
    Jacquet.power (Set.range (σ.comp i)) 1 ≠ ⊤ := by
  have := P.finite
  intro he
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨L,F,hF,hvF,hL,hg,hb⟩ := h.absorption he v
  obtain ⟨R,hR,hk,f,hf,hfv⟩ := compact_tests hr hv
  let B : S → End ℂ V := fun X ↦ σ X.val
  have hm : F ≤ ⨆ j, L.map (B j) := by
    refine hb.trans (iSup_le fun y ↦ Submodule.map_le_iff_le_comap.mpr fun w hw ↦ ?_)
    let p := (LinearMap.applyₗ w).comp σ.toLinearMap
    have hh : Submodule.span ℂ S ≤ (⨆ j, L.map (B j)).comap p := by
      refine Submodule.span_le.mpr fun X hX ↦ ?_
      exact (le_iSup (fun j ↦ L.map (B j)) ⟨X,hX⟩) ⟨w,hw,rfl⟩
    exact hh (hs (Set.mem_range_self y))
  apply hfv
  refine moment_vanishing (σ H) B L F R hL hm ?_ f hf v hvF
  rintro ⟨X,hX⟩
  obtain ⟨Y,Z,n,hn,hz,hx,hy⟩ := hp X hX
  refine ⟨σ Y,n,hn,?_,?_,fun w hw ↦ hg Y w hw,?_⟩
  · have hh := σ.map_lie H X
    rw [hx,map_smul,LieRing.of_associative_ring_bracket,Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul,Nat.cast_comm] at hh
    change σ H * σ X = σ X * (σ H + n)
    rw [mul_add,add_comm]
    exact sub_eq_iff_eq_add.mp hh.symm
  · have hh := σ.map_lie Y H
    rw [hy,map_smul,LieRing.of_associative_ring_bracket,Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul] at hh
    rw [add_mul,add_comm]
    exact (sub_eq_iff_eq_add.mp hh.symm).symm
  intro q hq
  change q.comp (σ X + σ Y) ∈ R
  rw [← map_add,hz]
  exact hk Z q hq

end Langlands.HarishChandra.Osborne
