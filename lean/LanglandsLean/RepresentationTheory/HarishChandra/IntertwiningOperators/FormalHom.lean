import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily

/-! # Intertwining equations at the inverse spectral parameter -/

noncomputable section

open Module Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  (σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V) (δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ W)
  (F : ℕ → IntertwiningMap ρ τ)

/-- The compact maps give the coefficients of an intertwiner for the affine
actions, expanded in the inverse parameter.

Blueprint: harish_chandra.formal_hom
-/
def IsFormalHom : Prop :=
  (∀ X v, F 0 ((σ 1 X - σ 0 X) v) = (δ 1 X - δ 0 X) (F 0 v)) ∧
  ∀ n X v, F n (σ 0 X v) + F (n+1) ((σ 1 X - σ 0 X) v) =
    δ 0 X (F n v) + (δ 1 X - δ 0 X) (F (n+1) v)

variable {σ δ F}

/-- The constant coefficient of the difference after clearing the pole.

Blueprint: harish_chandra.formal_hom
-/
theorem IsFormalHom.leading (h : IsFormalHom σ δ F) (X : g) (v : V) :
    F 0 ((σ 1 X - σ 0 X) v) - (δ 1 X - δ 0 X) (F 0 v) = 0 :=
  sub_eq_zero.mpr (h.1 X v)

/-- Each higher coefficient of the difference vanishes.

Blueprint: harish_chandra.formal_hom
-/
theorem IsFormalHom.coefficients (h : IsFormalHom σ δ F) (n : ℕ) (X : g) (v : V) :
    F (n+1) ((σ 1 X - σ 0 X) v) - (δ 1 X - δ 0 X) (F (n+1) v) +
      (F n (σ 0 X v) - δ 0 X (F n v)) = 0 := by
  rw [sub_add_sub_comm,add_comm,add_comm ((δ 1 X - δ 0 X) _),h.2,sub_self]

end Langlands.HarishChandra
