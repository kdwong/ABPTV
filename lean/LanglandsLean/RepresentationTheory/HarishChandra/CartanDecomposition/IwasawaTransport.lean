import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaGrading

/-! # Transport an infinitesimal Iwasawa decomposition by an automorphism -/

noncomputable section

open scoped Classical
open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Osborne

variable {K g u : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] {P : HarishChandraPair K g} {i : u →ₗ⁅ℂ⁆ g}
  {a : Submodule ℂ g} {H : g} {B : Finset g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem ad_transport [Module.Finite ℂ g] (φ : g ≃ₗ⁅ℂ⁆ g) (X : g)
    (h : (ad ℂ g X).IsSemisimple) : (ad ℂ g (φ X)).IsSemisimple := by
  have he : ad ℂ g (φ X) = φ.toLinearEquiv.conjAlgEquiv ℂ (ad ℂ g X) := by
    apply LinearMap.ext
    intro Y
    change ⁅φ X,Y⁆ = φ ⁅X,φ.symm Y⁆
    rw [φ.map_lie,φ.apply_symm_apply]
  refine End.isSemisimple_of_squarefree_aeval_eq_zero ?_ (minpoly.aeval ℂ _)
  rw [he,minpoly.algEquiv_eq]
  exact h.minpoly_squarefree

set_option maxHeartbeats 2400000 in
/-- Carry the height element, the split sum and the paired root vectors together.

Blueprint: harish_chandra.iwasawa_transport
-/
theorem IsIwasawa.transport (h : IsIwasawa P i a H B) (φ : g ≃ₗ⁅ℂ⁆ g)
    (hk : ∀ U, φ (P.embedding U) = P.embedding U)
    (he : ∀ k X, φ (P.adjoint k X) = P.adjoint k (φ X)) :
    IsIwasawa P (φ.toLieHom.comp i) (a.map φ.toLinearMap) (φ H) (B.image φ) := by
  have := P.finite
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro Z hz
    have hz' : φ.symm Z ∈ center ℂ g := by
      intro X
      apply φ.injective
      change φ ⁅X,φ.symm Z⁆ = φ 0
      rw [φ.map_lie,φ.apply_symm_apply,show ⁅φ X,Z⁆ = 0 from hz _,map_zero]
    obtain ⟨U,hU,W,hW,hz₀⟩ := Submodule.mem_sup.mp (h.centre _ hz')
    obtain ⟨_,⟨X,rfl⟩,_,⟨Y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hU
    refine Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr
      ⟨_,⟨X,rfl⟩,_,⟨Y,rfl⟩,rfl⟩,φ W,?_,?_⟩
    · intro k
      rw [← he,show P.adjoint k W = W from hW k]
    change φ (i X) + P.embedding Y + φ W = Z
    change i X + P.embedding Y + W = φ.symm Z at hz₀
    rw [← hk Y,← map_add,← map_add,hz₀,φ.apply_symm_apply]
  · intro X
    obtain ⟨Y,U,A,hA,ha⟩ := h.sum (φ.symm X)
    refine ⟨Y,U,φ A,⟨A,hA,rfl⟩,?_⟩
    change X = φ (i Y) + P.embedding U + φ A
    rw [← hk U,← map_add,← map_add,← ha,φ.apply_symm_apply]
  · rintro _ ⟨A,hA,rfl⟩ U
    change killingForm ℂ g (φ A) (P.embedding U) = 0
    rw [← hk U,killingForm_of_equiv_apply,h.compact A hA]
  · rintro _ ⟨A,hA,rfl⟩ Y
    change killingForm ℂ g (φ A) (φ (i Y)) = 0
    rw [killingForm_of_equiv_apply,h.radical A hA]
  · rintro _ ⟨A,hA,rfl⟩ _ ⟨D,hD,rfl⟩
    change ⁅φ A,φ D⁆ = 0
    rw [← φ.map_lie,h.abelian A hA D hD,map_zero]
  · rintro _ ⟨A,hA,rfl⟩
    exact ad_transport φ A (h.semisimple A hA)
  · have hp := congrArg (Submodule.map φ.toLinearMap) h.span
    rw [Submodule.map_span,Submodule.map_span,← Set.range_comp] at hp
    rw [Finset.coe_image]
    exact hp
  intro X hx
  obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨W,U,n,hn,hs,h₁,h₂⟩ := h.pairs V hV
  exact ⟨φ W,U,n,hn,by rw [← map_add,hs,hk],by rw [← φ.map_lie,h₁,map_smul],
    by rw [← φ.map_lie,h₂,map_smul]⟩

end Langlands.HarishChandra.Osborne
