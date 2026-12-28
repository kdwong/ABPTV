import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting

/-! # Nilradicals in the inverse image of a parabolic -/

noncomputable section

namespace Langlands.HarishChandra.Parabolic

variable {p q b l m : Type*}
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing b] [LieAlgebra ℂ b] [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  (c : p →ₗ⁅ℂ⁆ q) (s : p →ₗ⁅ℂ⁆ b) (r : q →ₗ⁅ℂ⁆ l) (z : b →ₗ⁅ℂ⁆ m)

  (y : b →ₗ⁅ℂ⁆ l) (t : l →ₗ⁅ℂ⁆ q)

set_option maxHeartbeats 950000 in
/-- The vector space splitting needed for transitivity follows from
the inverse image square of parabolic subalgebras.

Blueprint: harish_chandra.preimage_radicals
-/
theorem preimage_radicals (hc : Function.Injective c) (hy : Function.Injective y)
    (hrt : ∀ X, r (t X) = X) (hr : ∀ X, r (c X) = y (s X))
    (hp : ∀ Z, r Z ∈ Set.range y → Z ∈ Set.range c) :
    ∃ e : (r.ker × z.ker) ≃ₗ[ℂ] (z.comp s).ker,
      (∀ u, c (e (u,0)).val = u.val) ∧ ∀ u v, s (e (u,v)).val = v.val := by
  let F : (z.comp s).ker →ₗ[ℂ] (r.ker × z.ker) :=
    { toFun := fun X ↦ (⟨c X.val - t (y (s X.val)),by
        rw [LieHom.mem_ker,map_sub,hrt,hr,sub_self]⟩,⟨s X.val,X.property⟩)
      map_add' := fun X Y ↦ Prod.ext (Subtype.ext (by
        change c (X.val + Y.val) - t (y (s (X.val + Y.val))) =
          (c X.val - t (y (s X.val))) + (c Y.val - t (y (s Y.val)))
        simp only [map_add]; abel)) (Subtype.ext (map_add s _ _))
      map_smul' := fun a X ↦ Prod.ext (Subtype.ext (by
        change c (a • X.val) - t (y (s (a • X.val))) = a • (c X.val - t (y (s X.val)))
        simp only [map_smul,smul_sub])) (Subtype.ext (map_smul s _ _)) }
  have hf : Function.Injective F := by
    intro X Y h
    have h₁ : c X.val - t (y (s X.val)) = c Y.val - t (y (s Y.val)) :=
      congrArg (fun u ↦ u.1.val) h
    have h₂ : s X.val = s Y.val := congrArg (fun u ↦ u.2.val) h
    rw [h₂] at h₁
    exact Subtype.ext (hc (sub_left_inj.mp h₁))
  have hg : Function.Surjective F := by
    rintro ⟨u,v⟩
    have h : r (u.val + t (y v.val)) = y v.val := by
      rw [map_add,hrt,LieHom.mem_ker.mp u.property,zero_add]
    obtain ⟨X,hX⟩ := hp _ ⟨v.val,h.symm⟩
    have hs : s X = v.val := hy (by rw [← hr,hX,h])
    have hz : X ∈ (z.comp s).ker := by
      change z (s X) = 0
      rw [hs,LieHom.mem_ker.mp v.property]
    refine ⟨⟨X,hz⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext hs)⟩
    change c X - t (y (s X)) = u.val
    rw [hs,hX,add_sub_cancel_right]
  let e := (LinearEquiv.ofBijective F ⟨hf,hg⟩).symm
  have he (u v) : F (e (u,v)) = (u,v) := e.symm_apply_apply _
  have hs (u v) : s (e (u,v)).val = v.val := congrArg (fun p ↦ p.2.val) (he u v)
  refine ⟨e,fun u ↦ ?_,hs⟩
  have h : c (e (u,0)).val - t (y (s (e (u,0)).val)) = u.val :=
    congrArg (fun p ↦ p.1.val) (he u 0)
  rw [hs,show (0 : z.ker).val = 0 from rfl,map_zero,map_zero,sub_zero] at h
  exact h

end Langlands.HarishChandra.Parabolic
