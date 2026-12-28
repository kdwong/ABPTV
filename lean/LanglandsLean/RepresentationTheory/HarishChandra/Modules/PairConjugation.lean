import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.InnerCoordinates

/-! # Composition and conjugation of embeddings of pairs -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  (P : HarishChandraPair K g) (k : K)

namespace PairEmbedding

/-- The inner automorphism of the pair.

Blueprint: harish_chandra.pair_conjugation
-/
def inner : PairEmbedding P P where
  i := (MulAut.conj k).toMonoidHom
  pull := (conjugation_coordinates P k).choose
  point := (conjugation_coordinates P k).choose_spec.2
  closed := (conjugation_coordinates P k).choose_spec.1
  b := ⟨P.adjoint k,fun {_ _} ↦ P.map_lie k _ _⟩
  faithful := by
    intro X Y he
    have h := congrArg (P.adjoint k⁻¹) (show P.adjoint k X = P.adjoint k Y from he)
    simpa only [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] using h
  equivariant := by
    intro h X
    change P.adjoint (k * h * k⁻¹) (P.adjoint k X) = P.adjoint k (P.adjoint h X)
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,inv_mul_cancel_right]
  di := (conjugation_tangent P k _ (conjugation_coordinates P k).choose_spec.2).choose
  tangent := (conjugation_tangent P k _ (conjugation_coordinates P k).choose_spec.2).choose_spec.2
  compatible := (conjugation_tangent P k _ (conjugation_coordinates P k).choose_spec.2).choose_spec.1

variable {P} {H L l m : Type*} [Group H] [Group L] [LieRing l] [LieAlgebra ℂ l]
  [LieRing m] [LieAlgebra ℂ m] {Q : HarishChandraPair H l} {R : HarishChandraPair L m}

/-- Composition of closed embeddings of algebraic pairs.

Blueprint: harish_chandra.pair_conjugation
-/
def comp (e : PairEmbedding Q P) (d : PairEmbedding R Q) : PairEmbedding R P where
  i := e.i.comp d.i
  pull := d.pull.comp e.pull
  point := fun k a ↦ (d.point k _).trans (e.point _ a)
  closed := d.closed.comp e.closed
  b := e.b.comp d.b
  faithful := e.faithful.comp d.faithful
  equivariant := fun k X ↦ (e.equivariant _ _).trans (congrArg e.b (d.equivariant k X))
  di := e.di.comp d.di
  tangent := fun Y f ↦ (d.tangent Y _).trans (e.tangent _ f)
  compatible := fun Y ↦ (e.compatible _).trans (congrArg e.b (d.compatible Y))

end PairEmbedding

end Langlands.HarishChandra
