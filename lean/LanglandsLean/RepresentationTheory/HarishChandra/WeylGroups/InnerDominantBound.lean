import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InnerWeights
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanHeightElement
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.FiniteVermaWeightBasis

/-! # Inner conjugacy and the maximum eigenvalue on a closed chamber -/

noncomputable section

open LieAlgebra LieModule Module RootPairing
open scoped Classical

namespace Langlands.HarishChandra.Jacquet

open RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {s : Type u} [LieRing s] [LieAlgebra ℂ s] [Module.Finite ℂ s] [IsKilling ℂ s]
  (t : LieSubalgebra ℂ s) [t.IsCartanSubalgebra] (B : (IsKilling.rootSystem t).Base)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 3900000 in
/-- Dominant integral weights are maximal at a dominant conjugate.

Blueprint: harish_chandra.inner_dominant_bound
-/
theorem inner_dominant_bound {H H' : t} (a : s ≃ₗ[ℂ] s) (ha : a ∈ innerGroup s)
    (he : a H = H') (hp : ∀ i ∈ B.support, 0 ≤ (i.1 H').re)
    (χ : Dual ℂ t) (hχ : ∀ i : B.support, ∃ m : ℕ, χ (IsKilling.coroot i.1.1) = (m : ℂ)) :
    (χ H).re ≤ (χ H').re := by
  obtain ⟨D,_,hd,hpos⟩ := cartan_height_element t B
  let P := IsKilling.rootSystem t
  have hnn (i : t.root) (hi : B.IsPos i) : 0 ≤ (P.root i H').re := by
    refine hi.induction_on_add (fun k hk ↦ hp k hk) ?_
    intro k m n he hk hm
    change 0 ≤ ((IsKilling.rootSystem t).root n H').re
    rw [he,LinearMap.add_apply,Complex.add_re]
    exact add_nonneg hk (hp m hm)
  have hneg (i : t.root) (hi : (i.1 D).re < 0) : (P.root i H').re ≤ 0 := by
    let _ := P.indexNeg
    rcases Base.IsPos.or_neg B i with h | h
    · exact (not_lt_of_ge ((hpos i).mp h).le hi).elim
    have hr := hnn (-i) h
    change 0 ≤ (P.root (P.reflectionPerm i i) H').re at hr
    simpa only [P.root_reflectionPerm,P.reflection_apply_self,LinearMap.neg_apply,
      Complex.neg_re,neg_nonneg] using hr
  have hsum (xs : List t.root) (hx : ∀ i ∈ xs, (i.1 D).re < 0) :
      ((xs.map P.root).sum H').re ≤ 0 := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,LinearMap.add_apply,Complex.add_re]
      exact add_nonpos (hneg i (hx i List.mem_cons_self))
        (ih (fun j hj ↦ hx j (List.mem_cons_of_mem _ hj)))
  let b := nonnegativeRootSubalgebra t D
  have hc : IsCompl (positiveRootSubalgebra t (-D)).toSubmodule b.toSubmodule := by
    simpa only [neg_neg] using isCompl_positive_nonpositive_rootSubalgebra t (-D)
  have hv : ∃ (hb : t ≤ b) (d : b →ₗ⁅ℂ⁆ End ℂ ℂ)
      (N : Submodule (UniversalEnvelopingAlgebra ℂ s) (compactLieInducedModule b d)),
      (∀ Y : t, d (t.inclusion hb Y) 1 = χ Y) ∧
      Module.Finite ℂ (compactLieInducedModule b d ⧸ N) ∧
      N.mkQ (compactLieInducedGenerator b d 1) ≠ 0 := by
    choose m hm using hχ
    obtain ⟨hb,_,d,_,hw,_,_,hn,hf⟩ :=
      exists_nonzero_finite_verma_quotient_of_dominant_weight t D hd B hpos χ m hm
    exact ⟨hb,d,_,hw,hf,hn⟩
  obtain ⟨hb,d,N,hw,hf,hn⟩ := hv
  let V := compactLieInducedModule b d ⧸ N
  let _ : Module.Finite ℂ V := hf
  let _ : LieRingModule s V := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule ℂ s V
  let _ : LieModule ℂ s V := TauCeti.UniversalEnvelopingAlgebra.asLieModule ℂ s V
  obtain ⟨I,inst,v,wt,hwt,hwords,j,hj⟩ :=
    exists_finite_verma_quotient_weight_basis t b hb D hc d χ hw N hf hn
  let _ : Fintype I := inst
  have hw₁ (Y : t) (i) : (toEnd ℂ s V) Y (v i) = wt i Y • v i := hwt i Y
  obtain ⟨i,hi⟩ := inner_weights (toEnd ℂ s V) v a ha he
    (b := fun i ↦ wt i H) (c := fun i ↦ wt i H') (hw₁ H) (hw₁ H') j
  obtain ⟨xs,hx,hxs⟩ := hwords i
  rw [hj,hxs,LinearMap.add_apply] at hi
  rw [hi,Complex.add_re]
  exact add_le_of_nonpos_right (hsum xs hx)

end Langlands.HarishChandra.Jacquet
