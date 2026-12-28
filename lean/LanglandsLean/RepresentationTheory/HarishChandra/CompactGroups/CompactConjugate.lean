import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactRealForm

/-! # Complex conjugation on the representative functions -/

noncomputable section

open scoped Manifold ContDiff TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

variable {E H C K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group C] [TopologicalSpace C] [ChartedSpace H C] [CompactSpace C]
  [Group K] {G : ComplexAffineGroup K} {r : C →* K}

set_option maxHeartbeats 1500000 in
/-- The conjugate of a restricted regular function is again a restricted
regular function, on the whole compact real form.

Blueprint: unitary_shimura.compact_conjugate
-/
theorem IsCompactRealForm.conjugate (h : IsCompactRealForm I G r) (f : G.Coord) :
    ∃ g : G.Coord, ∀ k, G.point (r k) g = conj (G.point (r k) f) := by
  have hm : ContMDiff I 𝓘(ℝ,ℂ) ∞ (fun k ↦ conj (G.point (r k) f)) :=
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp (h.smooth f)
  apply h.representative _ hm
  let F (t : G.Coord ⊗[ℂ] G.Coord) (k x : C) :=
    conj (G.point (r x) (TensorProduct.rid ℂ G.Coord
      ((G.point (r k)).toLinearMap.lTensor G.Coord t)))
  have aux (t : G.Coord ⊗[ℂ] G.Coord) :
      ∃ V : Submodule ℂ (C → ℂ), Module.Finite ℂ V ∧ ∀ k, F t k ∈ V := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨⊥,inferInstance,fun k ↦ by simp [F,funext_iff]⟩
    | tmul a b =>
      let u := fun x ↦ conj (G.point (r x) a)
      refine ⟨Submodule.span ℂ {u},inferInstance,fun k ↦ ?_⟩
      refine Submodule.mem_span_singleton.mpr ⟨conj (G.point (r k) b),?_⟩
      funext x
      simp [F,u,LinearMap.lTensor_tmul,TensorProduct.rid_tmul]
    | add t s ht hs =>
      obtain ⟨V,hV,hv⟩ := ht
      obtain ⟨W,hW,hw⟩ := hs
      refine ⟨V ⊔ W,inferInstance,fun k ↦ Submodule.mem_sup.mpr ⟨_,hv k,_,hw k,?_⟩⟩
      funext x
      simp [F]
  obtain ⟨V,hV,hv⟩ := aux (Coalgebra.comul (R := ℂ) f)
  have hl : Submodule.span ℂ (Set.range (fun k x ↦ conj (G.point (r (x*k)) f))) ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    simp_rw [map_mul,G.point_mul]
    exact hv k
  exact Module.Finite.of_injective (Submodule.inclusion hl) (Submodule.inclusion_injective hl)

end Langlands.RealCoveringGroups
