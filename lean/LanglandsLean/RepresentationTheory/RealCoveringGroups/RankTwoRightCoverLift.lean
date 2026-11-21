import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactProductComparison
import Mathlib.Algebra.Ring.Periodic

/-! Descent of the right rotation in type B of rank two. -/

noncomputable section

open RealCoveringGroup

namespace Langlands.RealCoveringGroups

variable {A B R E : Type*}
  [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group R] [TopologicalSpace R]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

/-- Two long rotations with the same left projection and opposite right
projections give the lift of the right spin circle. The source
parameter of that circle has period four times pi. -/
theorem exists_rankTwo_rightLift_of_opposite_rotations
    (SR : AlgebraicDoubleCover B R)
    (p : E →* A × B) (hp : IsCoveringMap (p : E → A × B))
    (a : ℝ → A) (b : ℝ → B)
    (ha : ∀ s t, a (s + t) = a s * a t)
    (hb : ∀ s t, b (s + t) = b s * b t)
    (ha₀ : a 0 = 1)
    (cPlus cMinus : ℝ → E) (hplus : Continuous cPlus) (hminus : Continuous cMinus)
    (hplus₀ : cPlus 0 = 1) (hminus₀ : cMinus 0 = 1)
    (hplusadd : ∀ s t, cPlus (s + t) = cPlus s * cPlus t)
    (hminusadd : ∀ s t, cMinus (s + t) = cMinus s * cMinus t)
    (hProjPlus : ∀ t, p (cPlus t) = (a t, b t))
    (hProjMinus : ∀ t, p (cMinus t) = (a t, b (-t)))
    (hfull : cPlus (2 * Real.pi) = cMinus (2 * Real.pi))
    (γ : ℝ → R) (hγ : Topology.IsQuotientMap γ) (hγ₀ : γ 0 = 1)
    (hγadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hγfib : ∀ s t, γ s = γ t → ∃ k : ℤ, s = t + (k : ℝ) * (4 * Real.pi))
    (hγproj : ∀ t, SR.proj (γ t) = b t) :
    ∃ f : R →* E, Continuous f ∧ ∀ y, p (f y) = (1, SR.proj y) := by
  have hcommA (s t : ℝ) : Commute (a s) (a t) := by
    change a s * a t = a t * a s
    rw [← ha, ← ha, add_comm]
  have hcommB (s t : ℝ) : Commute (b s) (b t) := by
    change b s * b t = b t * b s
    rw [← hb, ← hb, add_comm]
  have hcomm (s t : ℝ) : Commute (cPlus s) (cMinus t) := by
    let f (u : ℝ) := cPlus s * cMinus u
    let g (u : ℝ) := cMinus u * cPlus s
    have hf : Continuous f := continuous_const.mul hminus
    have hg : Continuous g := hminus.mul continuous_const
    have h : (p : E → A × B) ∘ f = p ∘ g := by
      funext u
      change p (cPlus s * cMinus u) = p (cMinus u * cPlus s)
      rw [map_mul, map_mul, hProjPlus, hProjMinus]
      exact Prod.ext (hcommA s u).eq (hcommB s (-u)).eq
    exact congrFun (hp.eq_of_comp_eq hf hg h 0 (by simp [f, g, hminus₀])) t
  let u (t : ℝ) := cPlus (t / 2) * cMinus (-(t / 2))
  have hu : Continuous u :=
    (hplus.comp (continuous_id.div_const _)).mul (hminus.comp (continuous_id.div_const _).neg)
  have hu₀ : u 0 = 1 := by simp [u, hplus₀, hminus₀]
  have huadd (s t : ℝ) : u (s + t) = u s * u t := by
    have h : (s + t) / 2 = s / 2 + t / 2 := by ring
    change cPlus ((s + t) / 2) * cMinus (-((s + t) / 2)) = _
    rw [h, neg_add, hplusadd, hminusadd]
    exact (hcomm (t / 2) (-(s / 2))).mul_mul_mul_comm (cPlus (s / 2)) (cMinus (-(t / 2)))
  have hup (t : ℝ) : p (u t) = (1, b t) := by
    change p (cPlus (t / 2) * cMinus (-(t / 2))) = _
    rw [map_mul, hProjPlus, hProjMinus, neg_neg]
    refine Prod.ext ?_ ?_
    · change a (t / 2) * a (-(t / 2)) = 1
      rw [← ha, add_neg_cancel, ha₀]
    · change b (t / 2) * b (t / 2) = b t
      rw [← hb, show t / 2 + t / 2 = t by ring]
  have hufull : u (4 * Real.pi) = 1 := by
    change cPlus ((4 * Real.pi) / 2) * cMinus (-((4 * Real.pi) / 2)) = 1
    rw [show (4 * Real.pi) / 2 = 2 * Real.pi by ring, hfull, ← hminusadd, add_neg_cancel, hminus₀]
  have hper : Function.Periodic u (4 * Real.pi) := fun t ↦ by
    rw [huadd, hufull, mul_one]
  have hu_eq {s t : ℝ} (h : γ s = γ t) : u s = u t := by
    obtain ⟨k, rfl⟩ := hγfib s t h
    exact (hper.int_mul k) t
  let k := Function.surjInv hγ.surjective
  have hk (x : R) : γ (k x) = x := Function.rightInverse_surjInv hγ.surjective x
  let f : R →* E :=
    { toFun := fun x ↦ u (k x)
      map_one' := (hu_eq ((hk 1).trans hγ₀.symm)).trans hu₀
      map_mul' := fun x y ↦ by
        have he : γ (k (x * y)) = γ (k x + k y) := by rw [hγadd, hk, hk, hk]
        exact (hu_eq he).trans (huadd (k x) (k y)) }
  have hfcomp : (f : R → E) ∘ γ = u := funext fun t ↦ hu_eq (hk (γ t))
  refine ⟨f, hγ.continuous_iff.mpr (hfcomp.symm ▸ hu), fun y ↦ ?_⟩
  change p (u (k y)) = _
  rw [hup, ← hγproj, hk]

end Langlands.RealCoveringGroups
