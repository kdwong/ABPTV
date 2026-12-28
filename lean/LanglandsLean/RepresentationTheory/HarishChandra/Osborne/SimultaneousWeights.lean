import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.TraceNaturality
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.RefinedPolynomial
import Mathlib.Algebra.Polynomial.Roots

/-! # A common central action gives finitely many split weights -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u n : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [LieRing n] [LieAlgebra ℂ n] [Module.Finite ℂ g]
  {i : u →ₗ⁅ℂ⁆ g} {H Δ : g} {S : Set g} {j : n →ₗ⁅ℂ⁆ g}
  (hr : IsRefinement i H Δ S j)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι g)
  (ho : ∀ k l, k ≠ l → A k l ∈ LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S)
  (hs : LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S ⊔
    Submodule.span ℂ (Set.range fun k ↦ A k k) = ⊤)
  (ha : ∀ k, ⁅Δ,A k k⁆ = 0)

include hr ho hs ha

variable {R : Type*} {V : R → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module ℂ (V r)]

/-- Take the product of all the representations before applying the degree
argument, so the same polynomial annihilates every initial weight.

Blueprint: harish_chandra.simultaneous_weights
-/
theorem IsRefinement.simultaneous_weights
    (σ : ∀ r, g →ₗ⁅ℂ⁆ End ℂ (V r)) (v : ∀ r, V r)
    (η χ : R → ℂ) (hn : ∀ r, v r ≠ 0)
    (hv : ∀ r X, X ∈ S → σ r X (v r) = 0)
    (hη : ∀ r, σ r H (v r) = η r • v r)
    (hχ : ∀ r, σ r Δ (v r) = χ r • v r)
    (ht : ∀ d : ℕ, 0 < d → ∃ c : ℂ, ∀ r, (A.map (σ r) ^ d).trace (v r) = c • v r) :
    (Set.range η).Finite := by
  classical
  let π := productAction σ
  let q (r : R) : (∀ r, V r) →ₗ[ℂ] V r := LinearMap.proj r
  have hq (r) (X) (w) : q r (π X w) = σ r X (q r w) := rfl
  let C₀ : End ℂ (∀ r, V r) := LinearMap.pi fun r ↦ χ r • q r
  let D := π Δ - C₀
  have hd : D v = 0 := sub_eq_zero.mpr (funext hχ)
  have he (X w) : D (π X w) - π X (D w) = π ⁅Δ,X⁆ w := by
    have hc : C₀ (π X w) = π X (C₀ w) :=
      funext fun r ↦ (map_smul (σ r X) (χ r) (w r)).symm
    rw [π.map_lie,LieRing.of_associative_ring_bracket]
    simp only [D,LinearMap.sub_apply,End.mul_apply,map_sub,hc,sub_sub_sub_cancel_right]
  obtain ⟨p,hp,ha'⟩ := hr.polynomial A ho hs ha π v
    (fun X hx ↦ funext fun r ↦ hv r X hx) D hd he (by
      intro d hd'
      obtain ⟨c,hc⟩ := ht d hd'
      exact ⟨c,funext fun r ↦ (trace_natural A (q r) (hq r) d v).trans (hc r)⟩)
  refine p.roots.toFinset.finite_toSet.subset ?_
  rintro _ ⟨r,rfl⟩
  rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hp]
  have h₀ : aeval (σ r H) p (v r) = 0 := by
    change aeval (σ r H) p (q r v) = 0
    rw [← Jacquet.polynomial_intertwine (hq r H),ha',map_zero]
  have hm := Jacquet.polynomial_residue (A := σ r H) (S := ⊥)
    (fun w hw ↦ by rw [Submodule.mem_bot] at hw; rw [hw,map_zero]; exact Submodule.zero_mem _)
    (χ := η r) (v := v r) (by rw [hη,sub_self]; exact Submodule.zero_mem _) p
  rw [h₀,Submodule.mem_bot,zero_sub,neg_eq_zero] at hm
  exact (smul_eq_zero.mp hm).resolve_right (hn r)

end Langlands.HarishChandra.Osborne
