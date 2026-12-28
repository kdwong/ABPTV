import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetOrder
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Commutation relations on derivatives of bounded order -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jet

variable {ι L U : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup U] [Module ℂ U] (S T : L →ₗ[ℂ] End ℂ U)
  (q : U) (B : L →ₗ[ℂ] Dual ℂ L)

/-- An affine family of antirepresentations, with principal part
acting by multiplication by functions vanishing at the base point.

Blueprint: harish_chandra.jet_action
-/
structure IsAffineAction : Prop where
  bracket : ∀ X Y u, S X (S Y u) - S Y (S X u) = -S ⁅X,Y⁆ u
  affine : ∀ X Y u, (S+T) X ((S+T) Y u) - (S+T) Y ((S+T) X u) = -(S+T) ⁅X,Y⁆ u
  commute : ∀ X Y u, T X (T Y u) = T Y (T X u)
  lower : ∀ X n u, u ∈ order S q (n+1) → T X u ∈ order S q n
  graded : ∀ X Y n u, u ∈ order S q (n+1) →
    T X (S Y u) - S Y (T X u) - B Y X • u ∈ order S q n

variable [Fintype ι] (e z : ι → L)

/-- The two resolutions of the identity for the bilinear form.

Blueprint: harish_chandra.jet_action
-/
structure IsDualPair : Prop where
  left : ∀ X, ∑ i, B (z i) X • e i = X
  right : ∀ X, ∑ i, B X (e i) • z i = X

/-- Contraction with the derivative in the dual direction.

Blueprint: harish_chandra.jet_action
-/
def contraction (v : L →ₗ[ℂ] U) : U := ∑ i, S (z i) (v (e i))

variable {S T q B} (h : IsAffineAction S T q B)

include h

/-- The constant term is killed by the principal multipliers.

Blueprint: harish_chandra.jet_action
-/
theorem IsAffineAction.initial (X : L) : T X q = 0 :=
  h.lower X 0 q (mem_order S q 0)

/-- The coefficient of degree one in the bracket relation.

Blueprint: harish_chandra.jet_action
-/
theorem IsAffineAction.mixed (X Y : L) (u : U) :
    T X (S Y u) - T Y (S X u) = S Y (T X u) - S X (T Y u) - T ⁅X,Y⁆ u := by
  have he := h.affine X Y u
  simp only [LinearMap.add_apply,map_add,h.commute X Y] at he
  calc
    _ = S Y (T X u) - S X (T Y u) -
          (S X (S Y u) - S Y (S X u)) + (-(S ⁅X,Y⁆ u + T ⁅X,Y⁆ u)) := by
        rw [← he]
        abel
    _ = _ := by rw [h.bracket]; abel

end Langlands.HarishChandra.Jet
