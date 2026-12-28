import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairEmbedding

/-! # Closed embeddings of the compact algebraic groups -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

variable {H K L : Type*} [Group H] [Group K] [Group L]
  {A : ComplexAffineGroup H} {B : ComplexAffineGroup K} {C : ComplexAffineGroup L}

/-- The group map and its surjective pullback on regular functions.

Blueprint: harish_chandra.group_embedding
-/
structure GroupEmbedding (A : ComplexAffineGroup H) (B : ComplexAffineGroup K) where
  i : H →* K
  pull : B.Coord →ₐ[ℂ] A.Coord
  point : ∀ h f, A.point h (pull f) = B.point (i h) f
  closed : Function.Surjective pull

namespace GroupEmbedding

variable (e : GroupEmbedding A B)

/-- The differential characterized by pullback at the identity.

Blueprint: harish_chandra.group_embedding
-/
def di : A.Lie →ₗ⁅ℂ⁆ B.Lie := (Orbit.groupDifferential e.point).choose

theorem tangent (Y : A.Lie) (f : B.Coord) :
    A.tangent Y (e.pull f) = B.tangent (e.di Y) f :=
  (Orbit.groupDifferential e.point).choose_spec.1 Y f

/-- Injectivity on complex points.

Blueprint: harish_chandra.group_embedding_properties
-/
theorem injective : Function.Injective e.i := by
  intro x y h
  apply A.point.injective
  refine AlgHom.ext fun f ↦ ?_
  obtain ⟨a,rfl⟩ := e.closed f
  rw [e.point,e.point,h]

/-- Injectivity on identity derivations.

Blueprint: harish_chandra.group_embedding_properties
-/
theorem differential_injective : Function.Injective e.di := by
  intro X Y h
  refine Orbit.tangent_ext fun f ↦ ?_
  obtain ⟨a,rfl⟩ := e.closed f
  rw [e.tangent,e.tangent,h]

end GroupEmbedding

variable {l g : Type*} [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l}

namespace PairEmbedding

variable (e : PairEmbedding Q P)

/-- The closed group embedding in a closed embedding of pairs.

Blueprint: harish_chandra.group_embedding
-/
def toGroup : GroupEmbedding Q.group P.group := ⟨e.i,e.pull,e.point,e.closed⟩

/-- The two descriptions of its differential agree.

Blueprint: harish_chandra.group_embedding_properties
-/
theorem toGroup_di : e.toGroup.di = e.di :=
  ((Orbit.groupDifferential e.point).choose_spec.2 e.di e.tangent).symm

end PairEmbedding

end Langlands.HarishChandra
