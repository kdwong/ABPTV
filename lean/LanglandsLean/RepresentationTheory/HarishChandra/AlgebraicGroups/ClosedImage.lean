import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.ClosureGroup

/-! # Zariski closure of the image of a group homomorphism -/

noncomputable section

open Langlands.RealCoveringGroups Langlands.ReductiveGroups WithConv

namespace Langlands.HarishChandra

variable {K L : Type*} [Group K] [Group L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The closed subgroup has all regular functions by restriction and
contains the given image as a dense subgroup.

Blueprint: harish_chandra.closed_image
-/
theorem closed_image.{w} (G : ComplexAffineGroup K) (r : L →* K) :
    ∃ (H : Type w) (_ : Group H) (Q : ComplexAffineGroup H) (j : H →* K)
      (q : G.Coord →ₐ[ℂ] Q.Coord) (s : L →* H),
      Function.Injective j ∧ Function.Surjective q ∧
      (∀ h f, Q.point h (q f) = G.point (j h) f) ∧
      (∀ x, j (s x) = r x) ∧
      (∀ f, (∀ x, Q.point (s x) f = 0) → f = 0) ∧
      ∀ f, q f = 0 ↔ ∀ x, G.point (r x) f = 0 := by
  let ρ := (convolutionPoints G).toMonoidHom.comp r
  let S := ρ.range
  let I := (rationalSubgroupVanishingHopfIdeal S).toIdeal
  let H := WithConv ((G.Coord ⧸ I) →ₐ[ℂ] ℂ)
  let Q := closureGroup S G.finiteType
  let q := Ideal.Quotient.mkₐ ℂ I
  let j : H →* K := (convolutionPoints G).symm.toMonoidHom.comp
    (pullPoints (Bialgebra.Quotient.mkBialgHom I))
  have hj (h : H) : convolutionPoints G (j h) = toConv (h.ofConv.comp q) :=
    (convolutionPoints G).apply_symm_apply _
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective ℂ I
  have hp (h : H) (f : G.Coord) : Q.point h (q f) = G.point (j h) f :=
    (congrArg (fun p : WithConv (G.Coord →ₐ[ℂ] ℂ) ↦ WithConv.ofConv p f) (hj h)).symm
  have hi : Function.Injective j := by
    intro h h' he
    apply Q.point.injective
    refine AlgHom.ext fun a ↦ ?_
    obtain ⟨f,rfl⟩ := hq a
    rw [hp,hp,he]
  let u (x : L) : H := toConv (rationalSubgroupClosureEvaluation S (ρ.rangeRestrict x))
  have hu (x : L) : j (u x) = r x := by
    apply (convolutionPoints G).injective
    rw [hj]
    apply WithConv.ofConv_injective
    exact rationalSubgroupClosureEvaluation_comp S (ρ.rangeRestrict x)
  let s : L →* H :=
    { toFun := u
      map_one' := hi (by rw [hu,map_one,map_one])
      map_mul' x y := hi (by rw [hu,map_mul,map_mul,hu,hu]) }
  have hker (f) : q f = 0 ↔ ∀ x, G.point (r x) f = 0 := by
    change Ideal.Quotient.mk I f = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine (mem_rationalSubgroupVanishingIdeal S f).trans ⟨fun h x ↦ h (ρ.rangeRestrict x),?_⟩
    rintro h ⟨_,x,rfl⟩
    exact h x
  let E : ULift.{w} H ≃* H := MulEquiv.ulift
  let Q' : ComplexAffineGroup (ULift.{w} H) :=
    { Coord := Q.Coord
      finiteType := Q.finiteType
      point := E.toEquiv.trans Q.point
      point_one := Q.point_one
      point_mul := fun x y ↦ Q.point_mul (E x) (E y)
      separates := fun h ↦ Q.separates fun k ↦ h (ULift.up k) }
  refine ⟨ULift.{w} H,inferInstance,Q',j.comp E.toMonoidHom,q,E.symm.toMonoidHom.comp s,
    hi.comp E.injective,hq,fun x ↦ hp (E x),hu,?_,hker⟩
  intro f hf
  obtain ⟨g,rfl⟩ := hq f
  refine (hker g).mpr fun x ↦ ?_
  rw [← hu x,← hp]
  exact hf x

end Langlands.HarishChandra
