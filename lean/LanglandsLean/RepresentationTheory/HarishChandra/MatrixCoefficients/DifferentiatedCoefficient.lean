import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InvariantCoefficient

/-! # Differentiating regular coefficients at arbitrary points -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Orbit

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V} {Y : G.Lie} {T : End ℂ V}

/-- The left-invariant derivative acts on the vector in the coefficient.

Blueprint: harish_chandra.differentiated_coefficient
-/
theorem differentiated_coefficient (h : G.HasDifferential ρ Y T)
    (v : V) (f : Dual ℂ V) (a : G.Coord)
    (ha : ∀ k, G.point k a = f (ρ k v)) (k : K) :
    G.point k (Y.val a) = f (ρ k (T v)) := by
  obtain ⟨b,hb,hb'⟩ := invariant_value G Y a k
  obtain ⟨c,hc,hc'⟩ := h v (f.comp (ρ k))
  have he : b = c := G.separates fun z ↦ by rw [hb,hc,ha,map_mul,End.mul_apply]; rfl
  rw [← hb',he,hc']
  rfl

end Langlands.HarishChandra.Orbit
