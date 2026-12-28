import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.DominantVermaQuotient

/-! # A regular complex Cartan element representing height -/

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

set_option maxHeartbeats 1200000 in
/-- Root height is evaluation at a regular element.

Blueprint: harish_chandra.cartan_height_element
-/
theorem cartan_height_element :
    ∃ H : t, (∀ i : t.root, i.1 H = (B.height i : ℂ)) ∧
      (∀ i : t.root, (i.1 H).re ≠ 0) ∧ ∀ i : t.root, B.IsPos i ↔ 0 < (i.1 H).re := by
  let f := B.toWeightBasis.sumCoords
  let H := (Module.evalEquiv ℂ t).symm f
  let P := IsKilling.rootSystem t
  have he (i : t.root) : i.1 H = (B.height i : ℂ) := by
    change P.root i H = _
    rw [show P.root i H = f (P.root i) from Module.apply_evalEquiv_symm_apply ℂ t _ f]
    obtain ⟨c,_,_,hc⟩ := B.exists_root_eq_sum_int i
    rw [hc,map_sum,B.height_eq_sum hc,Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h := B.toWeightBasis.sumCoords_self_apply (i := ⟨j,hj⟩)
    rw [B.toWeightBasis_apply] at h
    rw [map_zsmul,show f (P.root j) = 1 from h,zsmul_eq_mul,mul_one]
  refine ⟨H,he,fun i ↦ ?_,fun i ↦ ?_⟩
  · simpa only [he,Complex.intCast_re,ne_eq,Int.cast_eq_zero] using B.height_ne_zero i
  · rw [he,Complex.intCast_re,Int.cast_pos]
    rfl

end Langlands.HarishChandra.Jacquet
