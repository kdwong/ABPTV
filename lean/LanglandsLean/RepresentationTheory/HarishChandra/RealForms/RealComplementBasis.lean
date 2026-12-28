import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealSpanningVectors
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Real bases from a family of lifts in a quotient -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {V W J : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [Fintype J] [Module.Finite ℂ W]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1950000 in
/-- A complementary real basis may be chosen with fixed lifts in a given family.

Blueprint: harish_chandra.real_complement_basis
-/
theorem real_complement_basis (σ : V →ₗ⋆[ℂ] V) (hσ : Function.Involutive σ)
    (U : Submodule ℂ V) (hu : ∀ v ∈ U, σ v ∈ U)
    (b : W →ₗ[ℂ] V) (hb : Function.Injective b)
    (Z : J → W) (hz : ∀ j, σ (b (Z j)) = b (Z j))
    (hs : ∀ w, b w ∈ Submodule.span ℂ (Set.range fun j ↦ b (Z j)))
    (hc : IsCompl U (Submodule.span ℂ (Set.range fun j ↦ b (Z j))))
    (T : Set V) (ht : ∀ v ∈ T, v + σ v ∈ T ∧ Complex.I • (v - σ v) ∈ T)
    (hg : U ⊔ Submodule.span ℂ T = ⊤) :
    ∃ (n : ℕ) (Y : Basis (Fin n) ℂ W) (X : Fin n → V), ∀ i,
      Y i ∈ Submodule.span ℝ (Set.range Z) ∧ X i ∈ T ∧ σ (X i) = X i ∧ X i + b (Y i) ∈ U := by
  classical
  let L := {w : W | w ∈ Submodule.span ℝ (Set.range Z) ∧ ∃ v ∈ T, σ v = v ∧ v + b w ∈ U}
  have hL : U ⊔ (Submodule.span ℂ L).map b = ⊤ := by
    apply top_unique
    rw [← hg,← real_spanning_vectors σ hσ T ht]
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro v ⟨hv,hv'⟩
    obtain ⟨u,hu',z,hz',he⟩ := Submodule.mem_sup.mp (show
        v ∈ U ⊔ Submodule.span ℂ (Set.range fun j ↦ b (Z j)) from
      by rw [hc.sup_eq_top];exact Submodule.mem_top)
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz'
    obtain ⟨w,_,hw⟩ := real_linear_sum hσ U.subtype
      (fun x ↦ ⟨⟨σ x.val,hu x.val x.property⟩,rfl⟩) (Z := fun j ↦ b (Z j))
        hz hv' ⟨u,hu'⟩ c he.symm
    let y := ∑ j, (c j).re • Z j
    have hy : y ∈ Submodule.span ℝ (Set.range Z) :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun j ↦ (c j).re,rfl⟩
    have hd : v = w.val + b y := by
      unfold y
      rw [map_sum]
      simp only [← Complex.coe_smul,map_smul]
      exact hw
    have hneg : -y ∈ L := ⟨Submodule.neg_mem _ hy,v,hv,hv',by
      rw [hd,map_neg,add_neg_cancel_right]
      exact w.property⟩
    exact Submodule.mem_sup.mpr ⟨w.val,w.property,_,⟨y,by
      have hf := (Submodule.span ℂ L).neg_mem (Submodule.subset_span hneg)
      rw [neg_neg] at hf
      exact hf,rfl⟩,hd.symm⟩
  have htop : Submodule.span ℂ L = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨v,hv,_,⟨y,hy,rfl⟩,h⟩ := Submodule.mem_sup.mp
      (show b x ∈ U ⊔ (Submodule.span ℂ L).map b by rw [hL];exact Submodule.mem_top)
    have hv' := Submodule.disjoint_def.mp hc.disjoint v hv (by
      rw [eq_sub_of_add_eq h]
      exact Submodule.sub_mem _ (hs x) (hs y))
    have he : y = x := hb (by rwa [hv',zero_add] at h)
    exact he ▸ hy
  obtain ⟨A,ha,he,hi⟩ := exists_linearIndependent ℂ L
  let D : Basis A ℂ W := Basis.mk hi (by rw [Subtype.range_coe,he,htop])
  let _ := FiniteDimensional.fintypeBasisIndex D
  let Y := D.reindex (Fintype.equivFin A)
  have hy (i) : Y i ∈ L := by
    unfold Y D
    rw [Basis.reindex_apply,Basis.mk_apply]
    exact ha (Subtype.property _)
  choose X hX using fun i ↦ (hy i).2
  exact ⟨_,Y,X,fun i ↦ ⟨(hy i).1,hX i⟩⟩

end Langlands.HarishChandra
