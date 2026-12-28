import LanglandsLean.RepresentationTheory.HarishChandra.Families.SpectralLine
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularVectors

/-! # Exceptional parameters in the choice of a coefficient -/

noncomputable section

open Module

namespace Langlands.HarishChandra

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ ℂ ↦ (l : ℂ → ℂ)))

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {S : Set ℂ} {z₀ x : ℂ}

/-- A coefficient giving rational ratios can vanish only finitely often
on the line where the vector is nonzero.

Blueprint: harish_chandra.exceptional_values
-/
theorem finite_zero_coefficient (v : ℂ → V)
    (h : ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, v z ∈ U)
    (hn : ∀ z ∈ S, v z ≠ 0) (c : ℂ → ℂ)
    (hc : ∀ f : Dual ℂ V, ∃ p ∈ R, ∃ q ∈ R, p z₀ ≠ 0 ∧
      ∀ z ∈ S, p z * f (v z) = q z * c z) :
    {z ∈ S | c z = 0}.Finite := by
  classical
  obtain ⟨n,e,l,he,_⟩ := finite_expansion v h 0
  choose p hp q _ h₀ hq using fun i ↦ hc (l i)
  have hf (i : Fin n) : {z | p i z = 0}.Finite := by
    by_contra hh
    exact h₀ i (zero_on_infinite_line hh z₀ _ (hp i) fun _ h ↦ h)
  refine (Set.finite_iUnion hf).subset ?_
  rintro z ⟨hz,hz'⟩
  by_contra h'
  apply hn z hz
  have hl (i : Fin n) : l i (v z) = 0 := by
    have hne : p i z ≠ 0 := fun he ↦ h' (Set.mem_iUnion.mpr ⟨i,he⟩)
    exact (mul_eq_zero.mp (by rw [hq i z hz,hz',mul_zero] : p i z * l i (v z) = 0)).resolve_left hne
  exact (he z).trans (by simp only [hl,zero_smul,Finset.sum_const_zero])

/-- Clearing the exceptional factors leaves a regular quotient at x.

Blueprint: harish_chandra.exceptional_values
-/
theorem HasRegularValue.of_finite_exception {E : Set ℂ} {f : ℂ → ℂ} {a : ℂ}
    (h : HasRegularValue R (S \ E) x f a) (he : E.Finite) (hx : x ∉ E) :
    HasRegularValue R S x f a := by
  classical
  let w : ℂ → ℂ := ∏ y ∈ he.toFinset, (fun z ↦ z-y)
  have hw : w ∈ R := by
    apply (R).prod_mem
    intro y _
    exact (R).sub_mem (Algebra.subset_adjoin ⟨LinearMap.id,rfl⟩) ((R).algebraMap_mem y)
  have hwx : w x ≠ 0 := by
    simp only [w,Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun y hy ↦ sub_ne_zero.mpr
      (fun h ↦ hx (h.symm ▸ he.mem_toFinset.mp hy))
  obtain ⟨p,hp,q,hq,hn,hs,ha⟩ := h
  refine ⟨w*p,(R).mul_mem hw hp,w*q,(R).mul_mem hw hq,mul_ne_zero hwx hn,
    fun z hz ↦ ?_,by rw [Pi.mul_apply,Pi.mul_apply,mul_assoc,ha]⟩
  rw [Pi.mul_apply,Pi.mul_apply,mul_assoc]
  by_cases h' : z ∈ E
  · have hz' : w z = 0 := by
      simp only [w,Finset.prod_apply]
      exact Finset.prod_eq_zero (he.mem_toFinset.mpr h') (sub_self _)
    rw [hz',zero_mul,zero_mul]
  · rw [hs z ⟨hz,h'⟩]

end Langlands.HarishChandra
