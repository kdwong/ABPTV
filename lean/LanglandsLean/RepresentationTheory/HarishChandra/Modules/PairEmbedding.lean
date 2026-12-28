import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules

/-! # Closed embeddings of Harish-Chandra pairs -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]

/-- An injective Lie map with a compatible closed embedding of the
compact algebraic groups. The map on their Lie algebras is the
differential of the given group map.

Blueprint: harish_chandra.pair_embedding
-/
structure PairEmbedding (Q : HarishChandraPair H l) (P : HarishChandraPair K g) where
  i : H →* K
  pull : P.group.Coord →ₐ[ℂ] Q.group.Coord
  point : ∀ k a, Q.group.point k (pull a) = P.group.point (i k) a
  closed : Function.Surjective pull
  b : l →ₗ⁅ℂ⁆ g
  faithful : Function.Injective b
  equivariant : ∀ h X, P.adjoint (i h) (b X) = b (Q.adjoint h X)
  di : Q.group.Lie →ₗ⁅ℂ⁆ P.group.Lie
  tangent : ∀ Y f, Q.group.tangent Y (pull f) = P.group.tangent (di Y) f
  compatible : ∀ Y, P.embedding (di Y) = b (Q.embedding Y)

namespace PairEmbedding

variable {Q : HarishChandraPair H l} {P : HarishChandraPair K g} (e : PairEmbedding Q P)

/-- Injectivity on complex points follows from surjectivity of pullback.

Blueprint: harish_chandra.pair_embedding
-/
theorem injective : Function.Injective e.i := by
  intro x y h
  refine Q.group.point.injective (AlgHom.ext fun a ↦ ?_)
  obtain ⟨u, rfl⟩ := e.closed a
  rw [e.point, e.point, h]

/-- The compatibility with the Lie embeddings implies injectivity
of the compact differential.

Blueprint: harish_chandra.pair_embedding
-/
theorem differential_injective : Function.Injective e.di := by
  intro x y h
  apply Q.injective
  apply e.faithful
  rw [← e.compatible, ← e.compatible, h]

end PairEmbedding

end Langlands.HarishChandra
