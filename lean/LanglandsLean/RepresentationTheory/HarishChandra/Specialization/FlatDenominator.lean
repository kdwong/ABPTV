import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.UniformDenominator

/-! # Local vanishing of infinitesimally constant functions -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Orbit

/-- For a function killed by spanning derivations, vanishing at a point
implies vanishing on a principal neighbourhood of the point.

Blueprint: harish_chandra.flat_denominator
-/
theorem flat_denominator {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]
    [IsNoetherianRing A] (u : A →ₐ[ℂ] ℂ) (D : ι → End ℂ A)
    (ht : ∀ x ∈ RingHom.ker u, (∀ i, u (D i x) = 0) → x ∈ RingHom.ker u ^ 2)
    (hd : ∀ i x y, D i (x*y) = D i x * y + x * D i y)
    (a : A) (ha : u a = 0) (hh : ∀ i, D i a = 0) :
    ∃ t : A, u t = 1 ∧ t*a = 0 := by
  obtain ⟨t,ht',hs⟩ := uniform_denominator u D ht hd
  refine ⟨t,ht',hs {x | x = 0 ∨ x = a} ?_ ?_ a (Or.inr rfl)⟩
  · rintro x (rfl | rfl)
    · exact map_zero _
    exact ha
  · rintro i x (rfl | rfl)
    · exact Or.inl (map_zero _)
    exact Or.inl (hh i)

/-- Identity neighbourhood for a regular function with zero invariant
derivatives on a complex affine group.

Blueprint: harish_chandra.flat_denominator
-/
theorem identity_denominator {K : Type*} [Group K] (G : ComplexAffineGroup K)
    [Module.Finite ℂ G.Lie] (a : G.Coord) (ha : G.point 1 a = 0)
    (hd : ∀ Y : G.Lie, Y.val a = 0) :
    ∃ t : G.Coord, G.point 1 t = 1 ∧ t*a = 0 := by
  obtain ⟨t,ht,hs⟩ := identity_neighbourhood G
  refine ⟨t,ht,hs {x | x = 0 ∨ x = a} ?_ ?_ a (Or.inr rfl)⟩
  · rintro x (rfl | rfl)
    · exact map_zero _
    exact ha
  · rintro Y x (rfl | rfl)
    · exact Or.inl (map_zero _)
    exact Or.inl (hd Y)

end Langlands.HarishChandra.Orbit
