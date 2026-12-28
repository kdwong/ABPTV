import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactLocalization

/-! # The real algebra of scalar compact multipliers -/

noncomputable section

open scoped ComplexConjugate

namespace Langlands.RealCoveringGroups

variable {K H R X : Type*} [Group K] [Group H] [TopologicalSpace R] [TopologicalSpace X]
  (G : ComplexAffineGroup K) (i : H →* K) (a : R → K) (p : C(R, X))

/-- Real continuous functions on the compact quotient which pull back
to restrictions of left invariant regular functions.

Blueprint: unitary_shimura.real_multipliers
-/
def compactMultipliers : Subalgebra ℝ C(X, ℝ) where
  carrier := {u | ∃ f : K → ℂ, G.Regular f ∧ (∀ h k, f (i h * k) = f k) ∧
    ∀ r, f (a r) = (u (p r) : ℂ)}
  algebraMap_mem' r := ⟨fun _ ↦ r, ⟨algebraMap ℂ G.Coord r, fun _ ↦ AlgHom.commutes _ _⟩,
    fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' := by
    rintro u v ⟨f, ⟨t, ht⟩, hf, hu⟩ ⟨g, ⟨s, hs⟩, hg, hv⟩
    exact ⟨fun k ↦ f k + g k, ⟨t + s, fun k ↦ by rw [map_add, ht, hs]⟩,
      fun h k ↦ by simp only [hf, hg], fun r ↦ by simp only [hu, hv, ContinuousMap.add_apply, Complex.ofReal_add]⟩
  mul_mem' := by
    rintro u v ⟨f, ⟨t, ht⟩, hf, hu⟩ ⟨g, ⟨s, hs⟩, hg, hv⟩
    exact ⟨fun k ↦ f k * g k, ⟨t * s, fun k ↦ by rw [map_mul, ht, hs]⟩,
      fun h k ↦ by simp only [hf, hg], fun r ↦ by simp only [hu, hv, ContinuousMap.mul_apply, Complex.ofReal_mul]⟩

set_option maxHeartbeats 700000 in
/-- The real form of a left invariant regular function separates the
compact cosets after multiplying by a suitable complex scalar.

Blueprint: unitary_shimura.real_multipliers
-/
theorem compactMultipliers_separate {D : ComplexAffineGroup H}
    (φ : G.Coord →ₐ[ℂ] D.Coord) (hi : ∀ k u, D.point k (φ u) = G.point (i k) u)
    (hφ : Function.Surjective φ) (hD : D.IsReductive)
    (hp : Topology.IsQuotientMap p)
    (ha : ∀ s t, p s = p t ↔ ∃ h, i h * a t = a s)
    (hc : ∀ f, G.Regular f → Continuous (f ∘ a))
    (θ : K →* K) (he : ∀ s, θ (a s) = a s)
    (hh : ∀ h, ∃ h', θ (i h) = i h')
    (hθ : ∀ f, G.Regular f → G.Regular (fun k ↦ conj (f (θ k)))) :
    (compactMultipliers G i a p).SeparatesPoints := by
  intro x y hxy
  obtain ⟨s, rfl⟩ := hp.surjective x
  obtain ⟨t, rfl⟩ := hp.surjective y
  obtain ⟨f, ⟨u, hu⟩, hf, hn⟩ := HarishChandra.Parabolic.separate_cosets i φ hi hφ hD
    (a s) (a t) (fun h h' ↦ hxy ((ha s t).mpr ⟨h, h'⟩))
  let c := (f (a s) - f (a t))⁻¹
  let g := fun k ↦ c * f k
  have hr : G.Regular g := ⟨c • u, fun k ↦ by rw [map_smul, hu]; rfl⟩
  have hg (h : H) (k : K) : g (i h * k) = g k := congrArg (c * ·) (hf h k)
  let d : C(R, ℝ) := ⟨fun r ↦ (g (a r)).re, Complex.continuous_re.comp (hc g hr)⟩
  have hd : Function.FactorsThrough d p := by
    intro r r' h
    obtain ⟨b, hb⟩ := (ha r r').mp h
    exact congrArg Complex.re ((congrArg g hb.symm).trans (hg b _))
  let v := hp.lift d hd
  have hv (r : R) : v (p r) = (g (a r)).re := DFunLike.congr_fun (hp.lift_comp d hd) r
  refine ⟨v, ⟨v, ?_, rfl⟩, ?_⟩
  · obtain ⟨w, hw⟩ := hθ g hr
    refine ⟨fun k ↦ (g k + conj (g (θ k))) / 2, ?_, ?_, ?_⟩
    · refine ⟨(2⁻¹ : ℂ) • (c • u + w), fun k ↦ ?_⟩
      simp only [map_smul, map_add, hu, hw, smul_eq_mul]
      exact (div_eq_inv_mul _ _).symm
    · intro h k
      obtain ⟨h', he'⟩ := hh h
      simp only [hg, map_mul, he']
    · intro r
      simp only [he, hv, Complex.re_eq_add_conj]
  · rw [hv, hv, ← sub_ne_zero, ← Complex.sub_re]
    have e : g (a s) - g (a t) = 1 := by
      dsimp only [g, c]
      rw [← mul_sub, inv_mul_cancel₀ (sub_ne_zero.mpr hn)]
    rw [e, Complex.one_re]
    exact one_ne_zero

end Langlands.RealCoveringGroups
