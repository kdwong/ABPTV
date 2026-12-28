import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Complex.Basic

/-! # Uniform density of the restricted coordinate algebra -/

noncomputable section

namespace Langlands.HarishChandra.Jacquet

variable {L R : Type*} [TopologicalSpace L] [CompactSpace L]
  [CommRing R] [Algebra ℂ R]

/-- The complex Stone–Weierstrass theorem for a restriction homomorphism.

Blueprint: harish_chandra.compact_density
-/
theorem compact_density (r : R →ₐ[ℂ] C(L,ℂ))
    (hc : ∀ f, ∃ g, r g = star (r f))
    (hs : ∀ a b : L, a ≠ b → ∃ f, r f a ≠ r f b)
    (u : C(L,ℂ)) {ε : ℝ} (he : 0 < ε) : ∃ f, ∀ k, ‖u k - r f k‖ ≤ ε := by
  let S : StarSubalgebra ℂ C(L,ℂ) :=
    ⟨r.range, by rintro _ ⟨f,rfl⟩; exact hc f⟩
  have h : S.SeparatesPoints := by
    intro a b hab
    obtain ⟨f,hf⟩ := hs a b hab
    exact ⟨r f,⟨r f,⟨f,rfl⟩,rfl⟩,hf⟩
  have hu : u ∈ S.topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S h]
    trivial
  have hu' : u ∈ closure (S : Set C(L,ℂ)) := hu
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp hu' ε he
  obtain ⟨f,rfl⟩ := (show v ∈ r.range from hv)
  rw [dist_eq_norm] at hd
  exact ⟨f,fun k ↦ ((u-r f).norm_coe_le_norm k).trans hd.le⟩

end Langlands.HarishChandra.Jacquet
