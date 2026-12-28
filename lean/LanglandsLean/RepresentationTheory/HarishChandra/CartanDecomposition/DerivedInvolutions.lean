import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling

/-! # The derived projection commutes with real and complex involutions -/

noncomputable section

open LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {l g : Type*} [LieRing l] [LieAlgebra ℂ l] [Module.Finite ℂ l]
  [HasCentralRadical ℂ l] [LieRing g] [LieAlgebra ℂ g] {X Y Z : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000 in
/-- The derived component of a negative eigenvector is a negative eigenvector.

Blueprint: harish_chandra.derived_involutions
-/
theorem negative_derived_component (hz : Z ∈ center ℂ l) (hy : Y ∈ derivedSeries ℂ l 1)
    (he : X = Z + Y) (φ : l ≃ₗ⁅ℂ⁆ l) (hx : φ X = -X) : φ Y = -Y := by
  have hc : φ Z ∈ center ℂ l := by
    intro T
    obtain ⟨S,rfl⟩ := φ.surjective T
    change ⁅φ S,φ Z⁆ = 0
    rw [← φ.map_lie,show ⁅S,Z⁆ = 0 from hz S,map_zero]
  have hd : φ Y ∈ derivedSeries ℂ l 1 :=
    LieIdeal.derivedSeries_map_le (f := φ.toLieHom) 1 (LieIdeal.mem_map hy)
  have hm : φ Y + Y ∈ center ℂ l ⊓ derivedSeries ℂ l 1 := by
    refine ⟨?_,(derivedSeries ℂ l 1).add_mem hd hy⟩
    have ha : φ X + X = 0 := by rw [hx,neg_add_cancel]
    rw [he,map_add,add_add_add_comm] at ha
    rw [eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans ha)]
    exact (center ℂ l).neg_mem ((center ℂ l).add_mem hc hz)
  rw [TauCeti.center_inf_derivedSeries_eq_bot ℂ l,LieSubmodule.mem_bot] at hm
  exact eq_neg_iff_add_eq_zero.mpr hm

set_option maxHeartbeats 1500000 in
/-- The derived component in a stable subalgebra of a real Lie algebra is real.

Blueprint: harish_chandra.derived_involutions
-/
theorem real_derived_component (hz : Z ∈ center ℂ l) (hy : Y ∈ derivedSeries ℂ l 1)
    (he : X = Z + Y) {j : l →ₗ⁅ℂ⁆ g} (hj : Function.Injective j)
    {σ : g →ₗ⋆[ℂ] g} (hi : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hs : ∀ U, ∃ V, j V = σ (j U)) (hx : σ (j X) = j X) : σ (j Y) = j Y := by
  obtain ⟨W,hW⟩ := hs Z
  have hw : W ∈ center ℂ l := by
    intro U
    obtain ⟨V,hV⟩ := hs U
    apply hj
    have h := congrArg σ (congrArg j (show ⁅V,Z⁆ = 0 from hz V))
    rw [j.map_lie,hV,hb,hi,map_zero,map_zero] at h
    rw [j.map_lie,hW,map_zero,h]
  have hd : σ (j Y) ∈ (derivedSeries ℂ l 1).toSubmodule.map j.toLinearMap := by
    have hd : (derivedSeries ℂ l 1).toSubmodule =
        Submodule.span ℂ {⁅x,y⁆ | (x : l) (y : l)} := coe_derivedSeries_one_eq ℂ l
    have hm : Y ∈ (derivedSeries ℂ l 1).toSubmodule := hy
    rw [hd] at hm ⊢
    clear he hy
    induction hm using Submodule.span_induction with
    | mem T ht =>
      obtain ⟨U,V,rfl⟩ := ht
      obtain ⟨U',hU⟩ := hs U
      obtain ⟨V',hV⟩ := hs V
      refine ⟨⁅U',V'⁆,Submodule.subset_span ⟨U',V',rfl⟩,?_⟩
      change j ⁅U',V'⁆ = _
      rw [j.map_lie,j.map_lie,hb,hU,hV]
    | zero => rw [map_zero,map_zero];exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [map_add,map_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [map_smul,map_smulₛₗ]; exact Submodule.smul_mem _ _ hu
  obtain ⟨T,hT,ht⟩ := hd
  change j T = σ (j Y) at ht
  rw [he,map_add,map_add,← hW,← ht,← map_add,← map_add] at hx
  have hm : T - Y ∈ center ℂ l ⊓ derivedSeries ℂ l 1 := by
    refine ⟨?_,(derivedSeries ℂ l 1).sub_mem hT hy⟩
    have h : T - Y = Z - W := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm T]
      exact hj hx
    rw [h]
    exact (center ℂ l).sub_mem hz hw
  rw [TauCeti.center_inf_derivedSeries_eq_bot ℂ l,LieSubmodule.mem_bot,sub_eq_zero] at hm
  exact ht.symm.trans (congrArg j hm)

end Langlands.HarishChandra.Parabolic
