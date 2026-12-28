import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RegularDirection

/-! # Compact and infinitesimal actions on the radical -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  (A : Splitting e p) (B : Splitting e p')
  (ν : ℂ → LieCharacter ℂ l) (η : Dual ℂ g)

/-- Transport of the radical by the full compact Levi group.

Blueprint: harish_chandra.radical_adjoint
-/
theorem Splitting.radical_adjoint (h : H) :
    ∃ α : End ℂ B.r.ker, Function.Surjective α ∧
      ∀ X, B.radicalMap (α X) = P.adjoint (e.i h) (B.radicalMap X) := by
  have hs (h : H) (X : B.r.ker) : ∃ Y : B.r.ker,
      B.radicalMap Y = P.adjoint (e.i h) (B.radicalMap X) := by
    obtain ⟨Y,hY,h₁⟩ := B.stable h X.val
    rw [LieHom.mem_ker.mp X.property,map_zero] at h₁
    exact ⟨⟨Y,LieHom.mem_ker.mpr h₁⟩,hY⟩
  choose f hf using hs
  have hi : Function.Injective B.radicalMap := fun _ _ he ↦ Subtype.ext (B.injective he)
  let α : End ℂ B.r.ker :=
    { toFun := f h
      map_add' := fun X Y ↦ hi (by rw [hf,map_add,map_add,map_add,hf,hf])
      map_smul' := fun c X ↦ hi (by rw [RingHom.id_apply,hf,map_smul,map_smul,map_smul,hf]) }
  refine ⟨α,fun X ↦ ⟨f h⁻¹ X,hi ?_⟩,hf h⟩
  change B.radicalMap (f h (f h⁻¹ X)) = _
  rw [hf,hf,← End.mul_apply,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,End.one_apply]

/-- Restricted adjoint action of the Levi.

Blueprint: harish_chandra.radical_adjoint
-/
theorem Splitting.radical_derivation (Y : l) :
    let y := LieModule.toEnd ℂ p' B.r.ker (B.t Y)
    (∀ X, ⁅e.b Y,B.radicalMap X⁆ = B.radicalMap (y X)) ∧
      ∀ X Z, y ⁅X,Z⁆ = ⁅y X,Z⁆ + ⁅X,y Z⁆ := by
  constructor
  · intro X
    rw [← B.jt]
    exact (B.j.map_lie (B.t Y) X.val).symm
  · intro X Z
    exact Subtype.ext (leibniz_lie (B.t Y) X.val Z.val)

/-- The trace of the internal adjoint action on the radical is zero.

Blueprint: harish_chandra.radical_adjoint
-/
theorem Opposite.radical_trace {A : Splitting e p} {B : Splitting e p'} {a : l}
    (ho : Opposite A B a) (X : B.r.ker) :
    LinearMap.trace ℂ B.r.ker (ad ℂ B.r.ker X) = 0 := by
  have ht : LinearMap.ker B.r.toLinearMap ≤ LinearMap.ker (halfTrace B.r).toLinearMap := by
    refine ho.negative.trans (Submodule.span_le.mpr ?_)
    rintro Y ⟨_,c,hc,he⟩
    have h := lieCharacter_apply_lie (halfTrace B.r) (B.t a) Y
    rw [he,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne)
  have hx : halfTrace B.r X.val = 0 := ht X.property
  change (1/2 : ℂ) * LinearMap.trace ℂ B.r.ker (ad ℂ B.r.ker X) = 0 at hx
  exact (mul_eq_zero.mp hx).resolve_left (by norm_num)

end Langlands.HarishChandra.Parabolic
