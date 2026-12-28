import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexSpanParts
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.LieCentralizer
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules

/-! # Complexification of the compact Lie centralizer -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

variable {K J g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] {P : HarishChandraPair K g}
  {Z : J → P.group.Lie}

set_option maxHeartbeats 1300000 in
/-- Real parts of an element centralizing a real subset also centralize that subset.

Blueprint: harish_chandra.real_centralizer
-/
theorem real_centralizer (S : Set g)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    {σ : g →ₗ⋆[ℂ] g} (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hr : ∀ X ∈ S, σ X = X) (hf : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (U : P.group.Lie) (hu : P.embedding U ∈ lieCentralizer S) :
    ∃ X ∈ Submodule.span ℝ (Set.range Z), ∃ Y ∈ Submodule.span ℝ (Set.range Z),
      P.embedding X ∈ lieCentralizer S ∧ P.embedding Y ∈ lieCentralizer S ∧
      U = X + Complex.I • Y := by
  let W := Submodule.span ℝ (Set.range Z)
  let L := (P.embedding.toLinearMap.restrictScalars ℝ).comp W.subtype
  have h₀ : P.embedding U ∈ Submodule.span ℂ (Set.range L) := by
    refine Submodule.span_mono ?_ (hz U)
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨Z j,Submodule.subset_span ⟨j,rfl⟩⟩,rfl⟩
  obtain ⟨X,Y,he⟩ := complex_span_parts h₀
  change P.embedding U = P.embedding X.val + Complex.I • P.embedding Y.val at he
  have hfix (x : P.group.Lie) (hx : x ∈ W) : σ (P.embedding x) = P.embedding x := by
    induction hx using Submodule.span_induction with
    | mem _ hv => obtain ⟨j,rfl⟩ := hv; exact hf j
    | zero => simp
    | add u v _ _ hu hv => rw [map_add,map_add,hu,hv]
    | smul c u _ hu =>
      rw [← Complex.coe_smul,map_smul,map_smulₛₗ,Complex.conj_ofReal,hu]
  have hc : σ (P.embedding U) ∈ lieCentralizer S := by
    rw [mem_lieCentralizer]
    intro x hx
    have h := congrArg σ ((mem_lieCentralizer _ _).mp hu x hx)
    rwa [hb,hr x hx,map_zero] at h
  have hx := (lieCentralizer S).add_mem hu hc
  rw [he,map_add,map_smulₛₗ,hfix _ X.property,hfix _ Y.property,Complex.conj_I,
    neg_smul,add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ] at hx
  have hx' := ((lieCentralizer S).toSubmodule.smul_mem_iff (two_ne_zero : (2 : ℂ) ≠ 0)).mp hx
  have hy := (lieCentralizer S).sub_mem hu hx'
  rw [he,add_sub_cancel_left] at hy
  have hy' := ((lieCentralizer S).toSubmodule.smul_mem_iff Complex.I_ne_zero).mp hy
  exact ⟨X.val,X.property,Y.val,Y.property,hx',hy',
    P.injective (by rw [map_add,map_smul,he])⟩

end Langlands.HarishChandra
