import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Passing the Lie action and the grading to a quotient -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W u : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRing u] [LieAlgebra ℂ u]
  {σ : u →ₗ⁅ℂ⁆ End ℂ V} {δ : u →ₗ⁅ℂ⁆ End ℂ W}
  {A : End ℂ V} {B : End ℂ W}

/-- The quotient actions can be taken simultaneously.

Blueprint: harish_chandra.quotient_actions
-/
theorem quotient_actions (L : Submodule ℂ W)
    (hδ : ∀ X, L ≤ L.comap (δ X)) (hB : L ≤ L.comap B) :
    ∃ (τ : u →ₗ⁅ℂ⁆ End ℂ (W ⧸ L)) (D : End ℂ (W ⧸ L)),
      (∀ X w, L.mkQ (δ X w) = τ X (L.mkQ w)) ∧ ∀ w, L.mkQ (B w) = D (L.mkQ w) := by
  let τ : u →ₗ⁅ℂ⁆ End ℂ (W ⧸ L) :=
    { toFun X := L.mapQ L (δ X) (hδ X)
      map_add' := by
        intro X Y
        ext v
        change L.mkQ (δ (X + Y) v) = L.mkQ (δ X v) + L.mkQ (δ Y v)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro c X
        ext v
        change L.mkQ (δ (c • X) v) = c • L.mkQ (δ X v)
        rw [map_smul,LinearMap.smul_apply,map_smul]
      map_lie' := by
        intro X Y
        ext v
        change L.mkQ (δ ⁅X,Y⁆ v) = L.mkQ (δ X (δ Y v)) - L.mkQ (δ Y (δ X v))
        rw [δ.map_lie,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,
          End.mul_apply,End.mul_apply,map_sub] }
  exact ⟨τ,L.mapQ L B hB,fun _ _ ↦ rfl,fun _ ↦ rfl⟩

/-- A commutator identity descends to any surjective image.

Blueprint: harish_chandra.quotient_actions
-/
theorem graded_image {X : End ℂ W} {Y : End ℂ V} {c : ℂ}
    (q : W →ₗ[ℂ] V) (hq : Function.Surjective q)
    (hA : ∀ w, q (B w) = A (q w)) (hX : ∀ w, q (X w) = Y (q w))
    (he : ∀ w, B (X w) - X (B w) = c • X w) (v) :
    A (Y v) - Y (A v) = c • Y v := by
  obtain ⟨w,rfl⟩ := hq v
  simpa only [map_sub,hA,hX,map_smul] using congrArg q (he w)

end Langlands.HarishChandra.Jacquet
