import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RestrictToFace
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeCentralizers

/-! # The nilradical as the sum of the outer and inner positive parts -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {V I g : Type*} [AddCommGroup V] [Module ℝ V] [LieRing g] [LieAlgebra ℂ g]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {l : Type*} [LieRing l] [LieAlgebra ℂ l]
  {J : V →ₗ[ℝ] l} {j : l →ₗ⁅ℂ⁆ g} {z : V} {r : I}

set_option maxHeartbeats 1450000 in
/-- A chamber and its open wall give the two positive summands of induction in stages.

Blueprint: harish_chandra.positive_face
-/
theorem HasRelativeWeights.positive_face {x u : V} (h : HasRelativeWeights D γ)
    (hj : Function.Injective j) (hD : ∀ v, j (J v) = D v)
    (hl : ∀ X : g, ⁅D z,X⁆ = 0 ↔ ∃ Y, j Y = X)
    (hz : γ r z = 0) (he : ∀ i, i ≠ r → 0 < γ i x * γ i z)
    (hu : 0 < γ r x * γ r u) :
    positivePart (D x) = positivePart (D z) ⊔ (positivePart (J u)).map j.toLinearMap := by
  have hc (i) (hi : γ i z = 0) : i = r := by
    by_contra hn
    have hh := he i hn
    rw [hi,mul_zero] at hh
    exact (lt_irrefl 0) hh
  have h' := h.restrict_to_face hj hD hl hc
  rw [← h'.positive_eq (x := x) (y := u) (fun _ ↦ hu)]
  refine le_antisymm (h.positive_le x _ ?_) (sup_le (h.positive_mono ?_) ?_)
  · rintro X f (rfl|⟨i,c,hc',rfl⟩) hx hp
    · exact False.elim ((lt_irrefl (0 : ℝ)) hp)
    by_cases hi : i = r
    · subst i
      obtain ⟨Y,rfl⟩ := (hl X).mp (by
        rw [hx,LinearMap.smul_apply,hz,smul_zero,Complex.ofReal_zero,zero_smul])
      apply Submodule.mem_sup_right
      exact ⟨Y,Submodule.subset_span ⟨_,hp,hj (by rw [j.map_lie,hD,hx,map_smul])⟩,rfl⟩
    have hh : 0 < (c • γ i) x * (c • γ i) z := by
      rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_mul_mul_comm]
      exact mul_pos (mul_self_pos.mpr hc') (he i hi)
    exact Submodule.mem_sup_left (Submodule.subset_span
      ⟨_,pos_of_mul_pos_right hh hp.le,hx z⟩)
  · intro i
    by_cases hi : i = r
    · exact Or.inl (hi.symm ▸ hz)
    exact Or.inr (by rw [mul_comm];exact he i hi)
  rintro _ ⟨Y,hY,rfl⟩
  rw [← hD]
  exact positivePart_map j hY

end Langlands.HarishChandra.Parabolic
