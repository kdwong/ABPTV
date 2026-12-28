import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.FixingClosure
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupFixedTangent
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealCentralizer
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subpair

/-! # The centralizer pair of a real subset -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Jacquet

universe γ

variable {K J : Type*} {g : Type γ} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2600000 in
/-- The centralizer pair with compact group the algebraic closure of the real stabilizer.

Blueprint: harish_chandra.centralizer_pair
-/
theorem CompactRealForm.centralizer_pair (M : CompactRealForm P.group Z) (S : Set g)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    {σ : g →ₗ⋆[ℂ] g} (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hr : ∀ X ∈ S, σ X = X) (hf : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j)) :
    ∃ (H : Type γ) (_ : Group H) (Q : HarishChandraPair H (lieCentralizer S))
      (j : PairEmbedding Q P),
      j.b = (lieCentralizer S).incl ∧
      (∀ X U, j.b X = P.embedding U → ∃ Z, j.di Z = U) ∧
      (∀ k X, X ∈ S → P.adjoint (j.i k) X = X) ∧
      ∀ f, j.pull f = 0 ↔ ∀ k, (∀ X ∈ S, P.adjoint (M.a k) X = X) →
        P.group.point (M.a k) f = 0 := by
  obtain ⟨H,hH,A,a,hA,hker,hfix,hreal⟩ :=
    M.fixing_closure.{_,_,_,γ} P.rational S
  have hst (h X) (hx : X ∈ lieCentralizer S) :
      P.adjoint (a.i h) X ∈ lieCentralizer S := by
    rw [mem_lieCentralizer] at hx ⊢
    intro Y hy
    have hh := congrArg (P.adjoint (a.i h)) (hx Y hy)
    rwa [P.map_lie,hfix h Y hy,map_zero] at hh
  have he (U) : P.embedding U ∈ lieCentralizer S ↔ ∃ Y, a.di Y = U := by
    constructor
    · intro hu
      have hd (V) (hv : V ∈ Submodule.span ℝ (Set.range Z))
          (hV : P.embedding V ∈ lieCentralizer S) : ∃ Y, a.di Y = V := by
        refine hreal V hv _ (P.differential V) ?_
        intro X hx
        change ⁅P.embedding V,X⁆ = 0
        rw [← lie_skew,(mem_lieCentralizer _ _).mp hV X hx,neg_zero]
      obtain ⟨X,hX,Y,hY,h₁,h₂,rfl⟩ := real_centralizer S hz hb hr hf U hu
      obtain ⟨x,hx⟩ := hd X hX h₁
      obtain ⟨y,hy⟩ := hd Y hY h₂
      exact ⟨x + Complex.I • y,by rw [map_add,map_smul,hx,hy]⟩
    rintro ⟨Y,rfl⟩
    rw [mem_lieCentralizer]
    intro X hx
    have hd : ⁅P.embedding (a.di Y),X⁆ = 0 :=
      a.fixed_tangent X (fun k ↦ hfix k X hx) Y (P.differential (a.di Y))
    rw [← lie_skew,hd,neg_zero]
  obtain ⟨Q,j,hj,hb',hcap⟩ := a.subpair hA (lieCentralizer S) hst he
  refine ⟨H,hH,Q,j,hb',hcap,by rw [hj];exact hfix,fun f ↦ ?_⟩
  rw [← hker]
  constructor
  · intro h
    refine A.separates fun k ↦ ?_
    rw [a.point,← hj,← j.point,h,map_zero,map_zero]
  intro h
  refine Q.group.separates fun k ↦ ?_
  rw [j.point,hj,← a.point,h,map_zero,map_zero]

end Langlands.HarishChandra.Jacquet
