import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CentralizerPair
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ReductiveCentralizer

/-! # The reductive centralizer pair of a family of split directions -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

open Jacquet

universe w

variable {g : Type w} {V K I T : Type*} [Group K] [AddCommGroup V] [Module ℝ V]
  [LieRing g] [LieAlgebra ℂ g] [Fintype T] {P : HarishChandraPair K g} {Z : T → P.group.Lie}
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V} [HasCentralRadical ℂ g]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 3400000 in
/-- Centralize any subset of real split directions, retaining both reductivity assertions.

Blueprint: harish_chandra.reductive_centralizer_pair
-/
theorem HasRelativeWeights.reductive_centralizer_pair (h : HasRelativeWeights D γ)
    (A : Set V) (m₀ : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (D v) = -D v)
    {σ : g →ₗ⋆[ℂ] g} (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hr : ∀ v, σ (D v) = D v)
    (hz' : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j)) :
    let S := D '' A
    ∃ (H : Type w) (_ : Group H) (Q : HarishChandraPair H (lieCentralizer S))
      (j : PairEmbedding Q P),
      HasCentralRadical ℂ (lieCentralizer S) ∧ HasCentralRadical ℂ Q.group.Lie ∧
      j.b = (lieCentralizer S).incl ∧
      (∀ X U, j.b X = P.embedding U → ∃ Z, j.di Z = U) ∧
      (∀ k X, X ∈ S → P.adjoint (j.i k) X = X) ∧
      ∀ f, j.pull f = 0 ↔ ∀ k, (∀ X ∈ S, P.adjoint (m₀.a k) X = X) →
        P.group.point (m₀.a k) f = 0 := by
  have := P.finite
  intro S
  have hs : ∀ X ∈ S, σ X = X := by
    rintro _ ⟨v,_,rfl⟩
    exact hr v
  obtain ⟨H,grp,Q,j,hj,hcap,hfix,hker⟩ := m₀.centralizer_pair S hz hb hs hz'
  have hred : HasCentralRadical ℂ (lieCentralizer S) := h.centralizer_reductive A
  have hcomp : HasCentralRadical ℂ Q.group.Lie := by
    refine h.intersection_reductive A θ hi ht (P.embedding.comp j.di)
      (P.injective.comp j.differential_injective) ?_
    intro X
    rw [hθ]
    constructor
    · rintro ⟨Y,rfl⟩
      refine ⟨?_,j.di Y,rfl⟩
      change P.embedding (j.di Y) ∈ lieCentralizer S
      rw [j.compatible,hj]
      exact (Q.embedding Y).property
    · rintro ⟨hX,U,hU⟩
      obtain ⟨Z₀,hZ₀⟩ := hcap ⟨X,hX⟩ U (by rw [hj];exact hU.symm)
      exact ⟨Z₀,by change P.embedding (j.di Z₀) = X;rw [hZ₀,hU]⟩
  exact ⟨H,grp,Q,j,hred,hcomp,hj,hcap,hfix,hker⟩

end Langlands.HarishChandra.Parabolic
