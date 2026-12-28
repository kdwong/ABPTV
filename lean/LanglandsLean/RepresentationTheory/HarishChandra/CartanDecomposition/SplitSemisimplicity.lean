import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexSpanParts
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeWeights

/-! # Semisimplicity on the complexified split space -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}
  {V I : Type*} [AddCommGroup V] [Module ℝ V]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


open Polynomial

/-- A squarefree annihilator can be constructed directly from the eigenvalues.

Blueprint: harish_chandra.split_semisimplicity
-/
theorem semisimple_of_weight_span {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (T : End ℂ E) (h : ⊤ ≤ Submodule.span ℂ {x | ∃ z : ℂ, T x = z • x}) :
    T.IsSemisimple := by
  let S := {c | End.HasEigenvalue T c}
  have : Fintype S := (End.finite_hasEigenvalue T).fintype
  let p : Polynomial ℂ := ∏ i : S, (X - C i.val)
  have hp : p.Separable := separable_prod_X_sub_C_iff.mpr Subtype.val_injective
  apply End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  refine LinearMap.ker_eq_top.mp (top_unique (h.trans (Submodule.span_le.mpr ?_)))
  rintro x ⟨z,hz⟩
  by_cases hx : x = 0
  · rw [hx];exact Submodule.zero_mem _
  let i : S := ⟨z,End.hasEigenvalue_of_hasEigenvector (f := T) (μ := z) (x := x)
    ⟨End.mem_eigenspace_iff.mpr hz,hx⟩⟩
  have hv : X - C z ∣ p := show X - C i.val ∣ p from
    Finset.dvd_prod_of_mem (fun j : S ↦ X - C j.val) (Finset.mem_univ i)
  obtain ⟨u,hu⟩ := hv
  change aeval T p x = 0
  rw [hu,mul_comm,map_mul,End.mul_apply,map_sub,aeval_X,aeval_C,
    LinearMap.sub_apply,hz]
  change aeval T u (z • x - z • x) = 0
  rw [sub_self,map_zero]

/-- Simultaneous split weights diagonalize the entire complex span.

Blueprint: harish_chandra.split_semisimplicity
-/
theorem HasRelativeWeights.complex_semisimple [Module.Finite ℂ g] (h : HasRelativeWeights D γ)
    (X : g) (hx : X ∈ Submodule.span ℂ (Set.range D)) : (ad ℂ g X).IsSemisimple := by
  obtain ⟨x,y,rfl⟩ := complex_span_parts hx
  refine semisimple_of_weight_span _ (le_trans h (Submodule.span_mono ?_))
  rintro Y ⟨f,_,hf⟩
  refine ⟨(f x : ℂ) + Complex.I * (f y : ℂ),?_⟩
  rw [ad_apply,add_lie,smul_lie,hf,hf,add_smul,smul_smul]

end Langlands.HarishChandra.Parabolic
