import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.SimultaneousWeights
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.RefinedEigenform

/-! # Ordinary exponents with common trace scalars -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

open Jacquet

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

/-- Choose an ordinary exponent on each module. All these choices lie
in a finite set independent of the dimensions of the ordinary quotients.

Blueprint: harish_chandra.simultaneous_exponents
-/
theorem IsRefinement.simultaneous_exponents
    (σ : ∀ r, g →ₗ⁅ℂ⁆ End ℂ (V r)) [∀ r, Module.Finite ℂ
      (V r ⧸ power (Set.range ((σ r).comp i)) 1)]
    (η : R → ℂ) (f : ∀ r, Dual ℂ (V r)) (hf : ∀ r, f r ≠ 0)
    (hu : ∀ r Y v, f r (σ r (i Y) v) = 0)
    (he : ∀ r v, f r (σ r H v) = η r • f r v)
    (ht : ∀ d : ℕ, 0 < d → ∃ c : ℂ, ∀ r v, (A.map (σ r) ^ d).trace v = c • v) :
    (Set.range η).Finite := by
  classical
  choose a χ hn _ hx hη hχ using fun r ↦
    hr.eigenform (σ r) (η r) (f r) (hf r) (hu r) (he r)
  let B := -A.transpose
  let L := LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S
  have hb : L ⊔ Submodule.span ℂ (Set.range fun k ↦ B k k) = ⊤ := by
    refine top_unique (hs.ge.trans (sup_le_sup le_rfl (Submodule.span_le.mpr ?_)))
    rintro _ ⟨k,rfl⟩
    change A k k ∈ Submodule.span ℂ (Set.range fun l ↦ B l l)
    have hm := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := fun l ↦ B l l) k)
    simpa only [B,Matrix.neg_apply,Matrix.transpose_apply,neg_neg] using
      (Submodule.neg_mem _ hm)
  have hneg : (Set.range (fun r ↦ -η r)).Finite := by
    refine hr.simultaneous_weights B (fun k l hkl ↦ L.neg_mem (ho l k hkl.symm)) hb
      (fun k ↦ by change ⁅Δ,-A k k⁆ = 0; rw [lie_neg,ha,neg_zero])
      (fun r ↦ negativeTranspose (σ r)) a (fun r ↦ -η r) (fun r ↦ -χ r) hn
      (fun r X hX ↦ LinearMap.ext fun v ↦ ?_) (fun r ↦ LinearMap.ext fun v ↦ ?_)
      (fun r ↦ LinearMap.ext fun v ↦ ?_) ?_
    · change -a r (σ r X v) = 0
      rw [hx r X hX,neg_zero]
    · change -a r (σ r H v) = (-η r) • a r v
      rw [hη,neg_smul]
    · change -a r (σ r Δ v) = (-χ r) • a r v
      rw [hχ,neg_smul]
    intro d hd
    obtain ⟨c,hc⟩ := ht d hd
    refine ⟨c,fun r ↦ LinearMap.ext fun v ↦ ?_⟩
    exact (trace_transpose A (σ r) d (a r) v).trans (by rw [hc,map_smul]; rfl)
  refine (hneg.image Neg.neg).subset ?_
  rintro _ ⟨r,rfl⟩
  exact ⟨-η r,⟨r,rfl⟩,neg_neg _⟩

end Langlands.HarishChandra.Osborne
