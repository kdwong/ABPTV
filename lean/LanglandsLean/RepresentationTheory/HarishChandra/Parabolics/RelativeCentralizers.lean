import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeWeights

/-! # Centralizers and positive summands on real faces -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {V I g : Type*} [AddCommGroup V] [Module ℝ V] [LieRing g] [LieAlgebra ℂ g]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HasRelativeWeights

variable (h : HasRelativeWeights D γ) {x y : V}
include h

/-- Centralizers increase on passage to the boundary.

Blueprint: harish_chandra.relative_centralizers
-/
theorem centralizes (he : ∀ i, γ i x = 0 → γ i y = 0)
    {X : g} (hx : ⁅D x,X⁆ = 0) : ⁅D y,X⁆ = 0 := by
  refine h.centralizer_le x (LinearMap.ker (ad ℂ g (D y))) ?_ X hx
  intro Y f hf hy hz
  have ht : f y = 0 := by
    rcases hf with rfl|⟨i,c,hc,rfl⟩
    · rfl
    rw [LinearMap.smul_apply,smul_eq_mul] at hz ⊢
    rw [he i ((mul_eq_zero.mp hz).resolve_left hc),mul_zero]
  change ⁅D y,Y⁆ = 0
  rw [hy,ht,Complex.ofReal_zero,zero_smul]

/-- The vanishing indices determine the centralizer.

Blueprint: harish_chandra.relative_centralizers
-/
theorem centralizer_iff (he : ∀ i, γ i x = 0 ↔ γ i y = 0) (X : g) :
    ⁅D x,X⁆ = 0 ↔ ⁅D y,X⁆ = 0 :=
  ⟨h.centralizes (fun i ↦ (he i).mp),h.centralizes (fun i ↦ (he i).mpr)⟩

/-- Moving from a face into its chamber preserves the positive eigenspaces.

Blueprint: harish_chandra.relative_centralizers
-/
theorem positive_mono (he : ∀ i, γ i x = 0 ∨ 0 < γ i x * γ i y) :
    positivePart (D x) ≤ positivePart (D y) := by
  refine h.positive_le x _ ?_
  rintro X f (rfl|⟨i,c,hc,rfl⟩) hx hp
  · exact False.elim ((lt_irrefl (0 : ℝ)) hp)
  have ht : 0 < γ i x * γ i y :=
    (he i).resolve_left fun hi ↦ hp.ne' (by rw [LinearMap.smul_apply,hi,smul_zero])
  have hh : 0 < (c • γ i) x * (c • γ i) y := by
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_mul_mul_comm]
    exact mul_pos (mul_self_pos.mpr hc) ht
  exact Submodule.subset_span ⟨_,pos_of_mul_pos_right hh hp.le,hx y⟩

/-- The positive summand is constant on each open chamber.

Blueprint: harish_chandra.relative_centralizers
-/
theorem positive_eq (he : ∀ i, 0 < γ i x * γ i y) :
    positivePart (D x) = positivePart (D y) :=
  le_antisymm (h.positive_mono fun i ↦ Or.inr (he i))
    (h.positive_mono fun i ↦ Or.inr (by rw [mul_comm];exact he i))

end HasRelativeWeights

end Langlands.HarishChandra.Parabolic
