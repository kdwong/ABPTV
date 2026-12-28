import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SectionSymbol

/-! # Division of sections with the same symbol -/

noncomputable section

open Module Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V M : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ K V} {g : (ℂ → V) →ₗ[ℂ] M}
  {T : End ℂ M} {F : Submodule ℂ M}

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {q : V →ₗ[ℂ] E} {a b : K → ℂ} {x y z : ℂ → V}

private theorem vector_polynomial {x : ℂ → V} (h : x ∈ polynomialVectors V) :
    ∃ p : PolynomialModule ℂ V, ∀ t, PolynomialModule.eval t p = x t := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,v,rfl⟩ := h
    exact ⟨PolynomialModule.single ℂ n v,fun _ ↦ PolynomialModule.eval_single _ _ _⟩
  | zero => exact ⟨0,fun _ ↦ map_zero _⟩
  | add f a _ _ hf ha =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := ha
    exact ⟨p+q,by simp only [map_add,hp,hq,Pi.add_apply,implies_true]⟩
  | smul c f _ hf =>
    obtain ⟨p,hp⟩ := hf
    exact ⟨c • p,by simp only [map_smul,hp,Pi.smul_apply,implies_true]⟩

/-- Multiplication by the coordinate on polynomial sections is injective.

Blueprint: harish_chandra.section_division
-/
theorem polynomialVectors.cancel (hx : x ∈ polynomialVectors V)
    (hy : y ∈ polynomialVectors V) (h : ∀ t : ℂ, t • x t = t • y t) : x = y := by
  obtain ⟨p,hp⟩ := vector_polynomial hx
  obtain ⟨p',hp'⟩ := vector_polynomial hy
  have he : p = p' := Jacquet.eval_ext
    (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))) fun t ht ↦ by
      rw [hp,hp']
      exact smul_right_injective V (show t ≠ 0 from ht.2) (h t)
  exact funext fun t ↦ by rw [← hp,← hp',he]

/-- Two sections with equal symbol have regular divided difference.

Blueprint: harish_chandra.section_division
-/
theorem HasSectionSymbol.divide (h : HasSectionSymbol ρ q g T F a x y)
    (h' : HasSectionSymbol ρ q g T F a x z)
    (hs : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (hg : ∀ x : ℂ → V, g (fun t ↦ t • x t) = T (g x)) (hi : Function.Injective T) :
    ∃ w ∈ regularSections ρ g (regularSpan T F), ∀ t : ℂ, y t - z t = t • w t := by
  have h₀ : (y-z) 0 = 0 := hs _ fun k ↦ by
    rw [Pi.sub_apply,map_sub,map_sub,h.value,h'.value,sub_self]
  obtain ⟨w,hw,he⟩ := polynomialVectors.divide ((polynomialVectors V).sub_mem h.poly h'.poly)
  simp only [h₀,zero_add] at he
  refine ⟨w,⟨hw,fun k ↦ ?_⟩,he⟩
  have hh := ((regularSpan T F).map T).sub_mem (h.leading k) (h'.leading k)
  have hkw : sectionTranslate ρ k (y-z) = fun t ↦ t • ρ k (w t) := by
    funext t
    change ρ k ((y-z) t) = _
    rw [he,map_smul]
  rw [sub_sub_sub_cancel_right,← map_sub,← map_sub,hkw,hg (fun t ↦ ρ k (w t))] at hh
  obtain ⟨v,hv,hv'⟩ := hh
  exact hi hv' ▸ hv

end Langlands.HarishChandra
