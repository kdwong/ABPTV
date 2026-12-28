import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DualRealPath
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Differentiating a scalar product on a finite real dual -/

noncomputable section

open Module
open scoped RealInnerProductSpace

namespace Langlands.HarishChandra.Jacquet

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1800000 in
/-- Invariance under the transposes implies skew symmetry of their derivative.

Blueprint: harish_chandra.transpose_skew
-/
theorem transpose_skew {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (B : InnerProductSpace.Core ℝ (Dual ℝ V)) (A : ℝ → End ℝ V) (D : End ℝ V)
    (h₀ : A 0 = 1) (hd : ∀ (v : V) (x : Dual ℝ V),
      HasDerivAt (fun t ↦ x (A t v)) (x (D v)) 0)
    (hi : ∀ t x y, B.inner ((A t).dualMap x) ((A t).dualMap y) = B.inner x y)
    (x y : Dual ℝ V) :
    B.inner x (D.dualMap y) = -B.inner (D.dualMap x) y := by
  classical
  let : InnerProductSpace.Core ℝ (Dual ℝ V) := B
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := Dual ℝ V)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (Dual ℝ V))
  let b := Module.finBasis ℝ V
  have hx (x : Dual ℝ V) : (∑ i, x (b i) • b.coord i) = x := by
    refine LinearMap.ext fun v ↦ ?_
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,Basis.coord_apply,map_sum,map_smul,
      smul_eq_mul,mul_comm] using congrArg x (b.sum_repr v)
  have hh (x : Dual ℝ V) :
      HasDerivAt (fun t ↦ (A t).dualMap x) (D.dualMap x) 0 := by
    have he : HasDerivAt (fun t ↦ ∑ i, ((A t).dualMap x) (b i) • b.coord i)
        (∑ i, (D.dualMap x) (b i) • b.coord i) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ (hd (b i) x).smul_const (b.coord i)
    simpa only [hx] using he
  have hs := (hh x).inner ℝ (hh y)
  have hid (x : Dual ℝ V) : (A 0).dualMap x = x := by rw [h₀]; rfl
  change HasDerivAt (fun t ↦ B.inner ((A t).dualMap x) ((A t).dualMap y))
    (B.inner ((A 0).dualMap x) (D.dualMap y) +
      B.inner (D.dualMap x) ((A 0).dualMap y)) 0 at hs
  simp only [hi,hid] at hs
  exact eq_neg_of_add_eq_zero_left (hs.unique (hasDerivAt_const _ _))

end Langlands.HarishChandra.Jacquet
