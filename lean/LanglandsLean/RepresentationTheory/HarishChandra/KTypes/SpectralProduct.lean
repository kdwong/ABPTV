import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DirectionBound
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.QuadraticEigenform
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSpectralForms

/-! # A uniform annihilator for one direction on compact eigenspaces -/

noncomputable section

open RealInnerProductSpace Module

namespace Langlands.HarishChandra.Casimir

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
  {Z : ι → End ℝ V} {c b : ℝ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- Every factor needed on the dual is detected on the original space.

Blueprint: harish_chandra.spectral_product
-/
theorem spectral_product (B : InnerProductSpace.Core ℝ (Dual ℝ V))
    (hB : ∀ i x y, B.inner x ((Z i).dualMap y) = -B.inner ((Z i).dualMap x) y)
    (hz : ∀ x, laplacian Z x = c • x) (hb : c ≤ b)
    (T : End ℝ V) (t : ι → ℝ) (hT : ∀ x, T x = ∑ i, t i • Z i x)
    (hint : ∀ r : ℝ, 0 ≤ r → ∀ v, v ≠ 0 → T (T v) = -r • v → ∃ n : ℤ, Real.sqrt r = (n : ℝ))
    (L : List ℝ) (hL : ∀ r : ℝ, 0 ≤ r → (∃ n : ℤ, Real.sqrt r = (n : ℝ)) →
      Real.sqrt r ≤ (∑ i, |t i|) * Real.sqrt b → r ∈ L)
    (x : V) : quadraticProduct T L x = 0 := by
  let : InnerProductSpace.Core ℝ (Dual ℝ V) := B
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := Dual ℝ V)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (Dual ℝ V))
  let D (i) := (Z i).dualMap
  have hd (q : Dual ℝ V) : T.dualMap q = ∑ i, t i • D i q := by
    ext v
    simp only [D,LinearMap.dualMap_apply,hT,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply]
  have hs (i u v) : ⟪u,D i v⟫ = -⟪D i u,v⟫ := hB i u v
  have ht (u v) : ⟪u,T.dualMap v⟫ = -⟪T.dualMap u,v⟫ := by
    rw [hd,hd,inner_sum,sum_inner,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left,real_inner_smul_right,hs,mul_neg]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun q ↦ ?_
  obtain ⟨s,f,hq,hn,he,hf⟩ := spectral_forms (Z := fun _ : Unit ↦ T) B (fun _ ↦ ht) q
  rw [hq,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  by_cases hu : f r = 0
  · rw [hu,LinearMap.zero_apply]
  have hf' (w) : f r (T (T w)) = -r * f r w := by
    have h := hf r hr w
    simp only [laplacian,Fintype.sum_unique,LinearMap.neg_apply,End.mul_apply,map_neg] at h
    rw [neg_mul,← h,neg_neg]
  have hu' : T.dualMap (T.dualMap (f r)) = -r • f r := by
    ext w
    exact hf' w
  have hle := direction_bound hs (dual_scalar hz) hb t hd (hn r hr) hu hu'
  obtain ⟨v,hv,hv'⟩ := he r hr
  simp only [laplacian,Fintype.sum_unique,LinearMap.neg_apply,End.mul_apply] at hv'
  have h₀ := hint r (hn r hr) v hv (by rw [neg_smul,← hv',neg_neg])
  exact quadraticProduct_eigenform T _ hf' L (hL r (hn r hr) h₀ hle) x

end Langlands.HarishChandra.Casimir
