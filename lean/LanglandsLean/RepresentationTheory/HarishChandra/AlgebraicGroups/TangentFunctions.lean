import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InvariantCoefficient

/-! # The evaluation of invariant derivations at the identity -/

noncomputable section

open Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups Module

namespace Langlands.HarishChandra.Orbit

variable {K : Type*} [Group K] {G : ComplexAffineGroup K}

attribute [local instance] counitAlgebra

/-- Evaluation on all regular functions determines a tangent vector.

Blueprint: harish_chandra.tangent_functions
-/
theorem tangent_ext {X Y : G.Lie} (h : ∀ f, G.tangent X f = G.tangent Y f) : X = Y := by
  apply (identityDerivationEquivLeftInvariant ℂ G.Coord).symm.injective
  exact Derivation.ext h

/-- The Leibniz rule at the identity.

Blueprint: harish_chandra.tangent_functions
-/
theorem tangent_product (G : ComplexAffineGroup K) (Y : G.Lie) (f g : G.Coord) :
    G.tangent Y (f*g) = G.point 1 f * G.tangent Y g + G.point 1 g * G.tangent Y f := by
  rw [G.point_one]
  exact (evaluateDerivationAtIdentity ℂ G.Coord Y.val).leibniz f g

/-- Extension to a left invariant derivation.

Blueprint: harish_chandra.tangent_functions
-/
theorem exists_tangent (G : ComplexAffineGroup K) (d : Dual ℂ G.Coord)
    (h : ∀ f g, d (f*g) = G.point 1 f * d g + G.point 1 g * d f) :
    ∃ X : G.Lie, ∀ f, G.tangent X f = d f := by
  rw [G.point_one] at h
  let D : Derivation ℂ G.Coord ℂ := Derivation.mk' d h
  exact ⟨identityDerivationEquivLeftInvariant ℂ G.Coord D,
    fun f ↦ counit_extendIdentityDerivation ℂ G.Coord D f⟩

theorem tangent_add (G : ComplexAffineGroup K) (Y Z : G.Lie) (a : G.Coord) :
    G.tangent (Y+Z) a = G.tangent Y a + G.tangent Z a :=
  map_add (Coalgebra.counit (R := ℂ)) (Y.val a) (Z.val a)

theorem tangent_smul (G : ComplexAffineGroup K) (c : ℂ) (Y : G.Lie) (a : G.Coord) :
    G.tangent (c • Y) a = c • G.tangent Y a :=
  map_smul (Coalgebra.counit (R := ℂ)) c (Y.val a)

theorem tangent_lie (G : ComplexAffineGroup K) (Y Z : G.Lie) (a : G.Coord) :
    G.tangent ⁅Y,Z⁆ a = G.tangent Y (Z.val a) - G.tangent Z (Y.val a) :=
  map_sub (Coalgebra.counit (R := ℂ)) (Y.val (Z.val a)) (Z.val (Y.val a))

end Langlands.HarishChandra.Orbit
