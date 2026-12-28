import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SectionAlgebra
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SectionDivision

/-! # Recovery of the Levi differential on the fibre -/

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

include h

set_option maxHeartbeats 650000 in
/-- A quadratic coordinate permits recovery of the corresponding
differential after evaluation of the constant terms.

Blueprint: harish_chandra.section_levi
-/
theorem fibre (h₀ : ∀ i v, q (L i v) = 0)
    (hd : ∀ i j, ∃ c : ℂ, ∀ v, q (D i (L j v)) = c • q v)
    (hs : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (hg : ∀ x : ℂ → V, g (fun t ↦ t • x t) = T (g x)) (hi : Function.Injective T)
    (i : ι) (ha : C i ∈ Submodule.span ℂ
      {f | ∃ i j, ∃ b ∈ Algebra.adjoin ℂ (Set.range C), f = C i * (C j * b)})
    {v : V} (hv : v ∈ regularSections.values ρ g (regularSpan T F)) :
    ∃ w ∈ regularSections.values ρ g (regularSpan T F), q w = q (D i v) := by
  obtain ⟨x,hx,rfl⟩ := regularSections.mem_values.mp hv
  obtain ⟨y,hy,u,hu,he,c,hc⟩ := second_order h h₀ hd ha hx
  obtain ⟨w,hw,hw'⟩ := (h i x hx).divide hy hs hg hi
  have eq : (fun t ↦ q (w t)) = (fun t ↦ q (D i (x t))) - u := by
    refine polynomialVectors.cancel (polynomialVectors.post q hw.1)
      ((polynomialVectors E).sub_mem (polynomialVectors.post (q.comp (D i)) hx.1) hu) ?_
    intro t
    have ht := congrArg q (hw' t)
    rw [map_sub,map_add,h₀,zero_add,map_smul,he,map_smul,← smul_sub] at ht
    exact ht.symm
  have hmem : w 0 ∈ regularSections.values ρ g (regularSpan T F) :=
    regularSections.mem_values.mpr ⟨w,hw,rfl⟩
  have hmem' : x 0 ∈ regularSections.values ρ g (regularSpan T F) :=
    regularSections.mem_values.mpr ⟨x,hx,rfl⟩
  let W := (regularSections.values ρ g (regularSpan T F)).toSubmodule
  refine ⟨_,W.add_mem hmem (W.smul_mem c hmem'),?_⟩
  have hv₀ : q (w 0) = q (D i (x 0)) - u 0 := congrFun eq 0
  rw [map_add,map_smul,hv₀,hc,sub_add_cancel]

end HasSectionSymbol

end Langlands.HarishChandra
