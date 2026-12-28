import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction

/-! # Invariance of the half trace under a change of parabolic -/

noncomputable section

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An isomorphism carrying the nilradical to the nilradical
transports the normalizing character.

Blueprint: harish_chandra.half_trace_change
-/
theorem halfTrace_change {p q l m : Type*}
    [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
    [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
    (r : p →ₗ⁅ℂ⁆ l) (s : q →ₗ⁅ℂ⁆ m) (u : q ≃ₗ⁅ℂ⁆ p)
    (h : ∀ Y, r (u Y) = 0 ↔ s Y = 0) (Y : q) :
    halfTrace r (u Y) = halfTrace s Y := by
  let a : s.ker ≃ₗ[ℂ] r.ker :=
    { toFun := fun x ↦ ⟨u x.val,(h x.val).mpr x.property⟩
      invFun := fun y ↦ ⟨u.symm y.val,(h _).mp (by rw [u.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x ↦ Subtype.ext (u.symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext (u.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add u _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul u _ _) }
  have ht : a.conj (LieModule.toEnd ℂ q s.ker Y) = LieModule.toEnd ℂ p r.ker (u Y) := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨w,rfl⟩ := a.surjective v
    change a ((LieModule.toEnd ℂ q s.ker Y) (a.symm (a w))) = _
    rw [a.symm_apply_apply]
    exact Subtype.ext (u.map_lie Y w.val)
  change (1 / 2 : ℂ) * LinearMap.trace ℂ r.ker (LieModule.toEnd ℂ p r.ker (u Y)) =
    (1 / 2 : ℂ) * LinearMap.trace ℂ s.ker (LieModule.toEnd ℂ q s.ker Y)
  rw [← ht, LinearMap.trace_conj']

end Langlands.HarishChandra.Parabolic
