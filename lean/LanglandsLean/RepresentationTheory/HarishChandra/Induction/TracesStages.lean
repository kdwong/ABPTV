import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicTraces

/-! # Normalizing characters in stages -/

noncomputable section

open LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q b l m : Type*}
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing b] [LieAlgebra ℂ b] [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  (c : p →ₗ⁅ℂ⁆ q) (s : p →ₗ⁅ℂ⁆ b) (r : q →ₗ⁅ℂ⁆ l) (z : b →ₗ⁅ℂ⁆ m)

set_option maxHeartbeats 550000 in
/-- Half traces add on an extension of one nilradical by another.

Blueprint: harish_chandra.traces_stages
-/
theorem halfTrace_stages [Module.Finite ℂ (z.comp s).ker] (hc : Function.Injective c)
    (e : (r.ker × z.ker) ≃ₗ[ℂ] (z.comp s).ker)
    (he : ∀ u, c (e (u,0)).val = u.val)
    (hs : ∀ u v, s (e (u,v)).val = v.val) (A : p) :
    halfTrace (z.comp s) A = halfTrace r (c A) + halfTrace z (s A) := by
  let i := e.toLinearMap.comp (LinearMap.inl ℂ r.ker z.ker)
  let j := e.toLinearMap.comp (LinearMap.inr ℂ r.ker z.ker)
  let a := (LinearMap.fst ℂ r.ker z.ker).comp e.symm.toLinearMap
  let d := (LinearMap.snd ℂ r.ker z.ker).comp e.symm.toLinearMap
  have h (x : (z.comp s).ker) : x = i (a x) + j (d x) := by
    change x = e ((e.symm x).1, 0) + e (0, (e.symm x).2)
    rw [← map_add]
    simp
  have hd (x : (z.comp s).ker) : (d x).val = s x.val := by
    obtain ⟨⟨u,v⟩, rfl⟩ := e.surjective x
    change (e.symm (e (u,v))).2.val = _
    rw [e.symm_apply_apply, hs]
  have ha (u : r.ker) : a (i u) = u := congrArg Prod.fst (e.symm_apply_apply (u,0))
  have hi : Function.Injective i := Function.LeftInverse.injective ha
  have hj : Function.Injective j := Function.LeftInverse.injective
    (show Function.LeftInverse d j from fun v ↦ congrArg Prod.snd (e.symm_apply_apply (0,v)))
  have : Module.Finite ℂ r.ker := Module.Finite.of_injective i hi
  have : Module.Finite ℂ z.ker := Module.Finite.of_injective j hj
  let D := LieModule.toEnd ℂ p (z.comp s).ker A
  let L := LieModule.toEnd ℂ q r.ker (c A)
  let M := LieModule.toEnd ℂ b z.ker (s A)
  have hu : a.comp (D.comp i) = L := by
    refine LinearMap.ext fun u ↦ ?_
    have hx : D (i u) = i (L u) := by
      refine Subtype.ext (hc ?_)
      change c ⁅A, (e (u,0)).val⁆ = c (e (L u, 0)).val
      rw [c.map_lie, he, he]
      rfl
    exact (congrArg a hx).trans (ha _)
  have hv : d.comp (D.comp j) = M := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    change (d (D (j v))).val = _
    rw [hd]
    change s ⁅A, (e (0,v)).val⁆ = _
    rw [s.map_lie, hs]
    rfl
  have ht := trace_decomposition i j a d h D
  rw [hu, hv] at ht
  change (1 / 2 : ℂ) * LinearMap.trace ℂ (z.comp s).ker D =
    (1 / 2 : ℂ) * LinearMap.trace ℂ r.ker L + (1 / 2 : ℂ) * LinearMap.trace ℂ z.ker M
  rw [ht, mul_add]

end Langlands.HarishChandra.Parabolic
