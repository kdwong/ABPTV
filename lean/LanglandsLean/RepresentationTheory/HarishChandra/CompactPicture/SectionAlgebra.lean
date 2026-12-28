import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SectionSymbol

/-! # Polynomial expressions in section symbols -/

noncomputable section

open Module Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V M : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ K V} {g : (ℂ → V) →ₗ[ℂ] M}
  {T : End ℂ M} {F : Submodule ℂ M}

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {q : V →ₗ[ℂ] E} {a b : K → ℂ} {x y z : ℂ → V}

namespace HasSectionSymbol

variable {ι : Type*} {C : ι → K → ℂ} {L D : ι → End ℂ V}
  (h : ∀ i, ∀ x ∈ regularSections ρ g (regularSpan T F),
    HasSectionSymbol ρ q g T F (C i) x (fun t ↦ L i (x t) + t • D i (x t)))

/-- Evaluation of a symbol at the identity.

Blueprint: harish_chandra.section_algebra
-/
theorem at_one (hs : HasSectionSymbol ρ q g T F a x y) : q (y 0) = a 1 • q (x 0) := by
  simpa only [map_one,End.one_apply] using hs.value 1

include h

/-- Every polynomial in the given symbols acts on the regular sections.

Blueprint: harish_chandra.section_algebra
-/
theorem adjoin (ha : a ∈ Algebra.adjoin ℂ (Set.range C)) :
    ∀ x ∈ regularSections ρ g (regularSpan T F), ∃ y, HasSectionSymbol ρ q g T F a x y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact fun x hx ↦ ⟨_,h i x hx⟩
  | algebraMap c => exact fun x hx ↦ ⟨_,constant c hx.1⟩
  | add a b _ _ ha hb =>
    intro x hx
    obtain ⟨_,hy⟩ := ha x hx
    obtain ⟨_,hz⟩ := hb x hx
    exact ⟨_,hy.add hz⟩
  | mul a b _ _ ha hb =>
    intro x hx
    obtain ⟨y,hy⟩ := hb x hx
    obtain ⟨z,hz⟩ := ha y (hy.regular hx)
    exact ⟨z,hz.mul hy⟩

set_option maxHeartbeats 750000 in
/-- Quadratic expressions have scalar first correction after evaluation.

Blueprint: harish_chandra.section_algebra
-/
theorem second_order (h₀ : ∀ i v, q (L i v) = 0)
    (hd : ∀ i j, ∃ c : ℂ, ∀ v, q (D i (L j v)) = c • q v)
    (ha : a ∈ Submodule.span ℂ
      {f | ∃ i j, ∃ b ∈ Algebra.adjoin ℂ (Set.range C), f = C i * (C j * b)})
    (hx : x ∈ regularSections ρ g (regularSpan T F)) :
    ∃ y, HasSectionSymbol ρ q g T F a x y ∧ ∃ u ∈ polynomialVectors E,
      (∀ t : ℂ, q (y t) = t • u t) ∧ ∃ c : ℂ, u 0 = c • q (x 0) := by
  induction ha using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨i,j,b,hb,rfl⟩ := ha
    obtain ⟨z,hz⟩ := adjoin h hb x hx
    obtain ⟨c,hc⟩ := hd i j
    let w := fun t : ℂ ↦ L j (z t) + t • D j (z t)
    have hw : HasSectionSymbol ρ q g T F (C j) z w := h j z (hz.regular hx)
    have hy := h i w (hw.regular (hz.regular hx))
    refine ⟨_,hy.mul (hw.mul hz),_,polynomialVectors.post (q.comp (D i)) hw.poly,
      fun t ↦ ?_,c * b 1,?_⟩
    · rw [map_add,h₀,map_smul,zero_add]
      rfl
    change q (D i (L j (z 0) + (0 : ℂ) • D j (z 0))) = _
    rw [zero_smul,add_zero,hc,hz.at_one,mul_smul]
  | zero =>
    refine ⟨_,show HasSectionSymbol ρ q g T F 0 x ((0 : ℂ) • x) from constant 0 hx.1,
      0,Submodule.zero_mem _,by simp,0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y,hy,u,hu,he,c,hc⟩ := ha
    obtain ⟨z,hz,v,hv,hf,d,hd⟩ := hb
    exact ⟨_,hy.add hz,_,Submodule.add_mem _ hu hv,
      fun t ↦ by rw [Pi.add_apply,map_add,he,hf,Pi.add_apply,smul_add],
      c+d,by rw [Pi.add_apply,hc,hd,add_smul]⟩
  | smul c a _ ha =>
    obtain ⟨y,hy,u,hu,he,d,hd⟩ := ha
    exact ⟨_,hy.smul c,_,Submodule.smul_mem _ c hu,
      fun t ↦ by rw [Pi.smul_apply,map_smul,he,Pi.smul_apply,smul_comm c t],
      c*d,by rw [Pi.smul_apply,hd,mul_smul]⟩

end HasSectionSymbol

end Langlands.HarishChandra
