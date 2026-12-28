import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSpectralForms
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DualDifference

/-! # The spectrum seen from a least compact eigenvalue -/

noncomputable section

namespace Langlands.HarishChandra.Casimir

variable {ι W V : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup V] [Module ℝ V] {Y : ι → Module.End ℝ W}
  {Z : ι → Module.End ℝ V} {P : ι → W →ₗ[ℝ] V} {a : ι → ι → ι → ℝ}
  {R : ι → ι → ℝ}

variable [Module.Finite ℝ V] {t c : ℝ}

/-- The shifted action on a list of restricted forms has nonnegative spectral
support at a least eigenvalue.

Blueprint: harish_chandra.difference_spectrum
-/
theorem difference_spectrum
    (hc : ∀ i j x, Z i (P j x) = P j (Y i x) + ∑ k, a i j k • P k x)
    (hR : ∀ j l, R j l = -(∑ i, ∑ k, a i j k * a i k l))
    (hy : ∀ x, laplacian Y x = c • x) (ht : 0 < t)
    (B : InnerProductSpace.Core ℝ (Module.Dual ℝ V))
    (hB : ∀ i x y, B.inner x ((Z i).dualMap y) = -B.inner ((Z i).dualMap x) y)
    (hmin : ∀ r : ℝ, ∀ v, v ≠ 0 → laplacian Z v = r • v → c ≤ r)
    (q : Module.Dual ℝ V) :
    ∃ (s : Finset ℝ) (f : ℝ → ι → Module.Dual ℝ W),
      (∀ r ∈ s, 0 ≤ t * (r - c)) ∧ Set.InjOn (fun r ↦ t * (r - c)) s ∧
      (∀ r ∈ s, difference (fun i j k ↦ -2 * a i j k) R (fun i ↦ t • (Y i).dualMap)
        t (f r) = (t * (r - c)) • f r) ∧
      (fun k ↦ t • q.comp (P k)) = ∑ r ∈ s, f r := by
  obtain ⟨s,p,hp,_,he,hf⟩ := spectral_forms B hB q
  refine ⟨s,fun r k ↦ t • (p r).comp (P k),?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨v,hv,hy⟩ := he r hr
    exact mul_nonneg ht.le (sub_nonneg.mpr (hmin r v hv hy))
  · exact fun i _ j _ h ↦ sub_left_inj.mp (mul_left_cancel₀ ht.ne' h)
  · intro r hr
    exact difference_eigenvector hc hR hy t (hf r hr)
  rw [hp]
  ext j x
  simp only [Finset.sum_apply,LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Finset.smul_sum]

end Langlands.HarishChandra.Casimir
