import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.ConvolutionPoints

/-! # The affine group of the closure of a subgroup of complex points -/

noncomputable section

open Langlands.RealCoveringGroups Langlands.ReductiveGroups WithConv

namespace Langlands.HarishChandra

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  (S : Subgroup (WithConv (A →ₐ[ℂ] ℂ)))

set_option quotPrecheck false

local notation "I₀" => (rationalSubgroupVanishingHopfIdeal S).toIdeal

theorem closureGroup_separates (x : A ⧸ I₀)
    (h : ∀ p : S, rationalSubgroupClosureEvaluation S p x = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I₀ x
  rw [Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
  apply (mem_rationalSubgroupVanishingIdeal S a).mpr
  intro p
  exact (congrArg (fun f : A →ₐ[ℂ] ℂ ↦ f a)
    (rationalSubgroupClosureEvaluation_comp S p)).symm.trans (h p)

/-- The complex affine group of the quotient by the vanishing Hopf ideal.

Blueprint: harish_chandra.closure_group
-/
def closureGroup (h : Algebra.FiniteType ℂ A) :
    ComplexAffineGroup (WithConv ((A ⧸ I₀) →ₐ[ℂ] ℂ)) where
  Coord := A ⧸ I₀
  finiteType := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ I₀)
    (Ideal.Quotient.mkₐ_surjective ℂ I₀)
  point := WithConv.equiv _
  point_one := by
    refine AlgHom.ext fun a ↦ ?_
    change (1 : WithConv ((A ⧸ I₀) →ₐ[ℂ] ℂ)).ofConv a = Coalgebra.counit (R := ℂ) a
    rw [AlgHom.convOne_apply,Algebra.algebraMap_self_apply]
  point_mul := convPoint_apply
  separates := by
    intro f g hfg
    apply sub_eq_zero.mp
    apply closureGroup_separates S
    intro p
    exact (map_sub (rationalSubgroupClosureEvaluation S p) f g).trans
      (sub_eq_zero.mpr (hfg (toConv (rationalSubgroupClosureEvaluation S p))))

end Langlands.HarishChandra
