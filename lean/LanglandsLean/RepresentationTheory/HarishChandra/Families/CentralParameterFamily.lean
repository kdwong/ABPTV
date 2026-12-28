import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CentralInducingCharacter

/-! # Extension at a prescribed central character -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l l₁ g g₁ : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing l₁] [LieAlgebra ℂ l₁]
  [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {P₁ : HarishChandraPair K g₁} {Q₁ : HarishChandraPair H l₁} {e₁ : PairEmbedding Q₁ P₁}
  {r : g₁ →ₗ⁅ℂ⁆ g} {s : l₁ →ₗ⁅ℂ⁆ l} {j : g →ₗ⁅ℂ⁆ g₁} {n : l →ₗ⁅ℂ⁆ l₁}
  {ι Ω : Type*} {u v : ι → Type*}
  [∀ i, LieRing (u i)] [∀ i, LieAlgebra ℂ (u i)]
  [∀ i, LieRing (v i)] [∀ i, LieAlgebra ℂ (v i)]
  {A : ∀ i, Splitting e (u i)} {B : ∀ i, Splitting e₁ (v i)}

set_option maxHeartbeats 1300000 in
/-- Adding the central character of the inducing representation and that
of the parameter makes the same scalar correction for every chamber and
every point of the parameter space.

Blueprint: harish_chandra.central_parameter_family
-/
theorem central_parameter_family (hr : IsCentralSplitting P₁ P r j)
    (he : ∀ Y, e₁.b (n Y) = j (e.b Y)) (he' : ∀ X, r (e₁.b X) = e.b (s X))
    (hp : ∀ i, ParabolicProjection r s (B i) (A i))
    (hop : ∀ i, ∃ k a, Opposite (A i) (A k) a)
    (χ : LieCharacter ℂ l₁) (hs : ∀ X, χ (n X) = 0) (ν₁ : LieCharacter ℂ l₁)
    {μ : Ω → LieCharacter ℂ l} {o : Ω} (hμ : μ o = ν₁.comp n) :
    ∃ η : Ω → LieCharacter ℂ l₁, η o = ν₁ ∧
      (∀ z Y, η z Y = ν₁ Y + μ z (s Y) - ν₁ (n (s Y))) ∧
      ∃ c : LieCharacter ℂ g₁, (∀ k X, c (P₁.adjoint k X) = c X) ∧
        (∀ Y, c (P₁.embedding Y) = 0) ∧
        ∀ i z X, c ((B i).j X) = χ ((B i).r X) + η z ((B i).r X) -
          μ z (s ((B i).r X)) := by
  let η : Ω → LieCharacter ℂ l₁ := fun z ↦
    ⟨ν₁.toLinearMap + (μ z).toLinearMap.comp s.toLinearMap -
      (ν₁.comp n).toLinearMap.comp s.toLinearMap,fun {X Y} ↦ by
        change ν₁ ⁅X,Y⁆ + μ z (s ⁅X,Y⁆) - ν₁ (n (s ⁅X,Y⁆)) = ⁅_,_⁆
        rw [s.map_lie,n.map_lie,lieCharacter_apply_lie,lieCharacter_apply_lie,
          lieCharacter_apply_lie,zero_add,sub_zero,Ring.lie_def,mul_comm,sub_self]⟩
  obtain ⟨c,hc,h₀,hc'⟩ :=
    central_inducing_character hr he he' hp hop χ hs (fun _ : Ω ↦ ν₁)
  have hz (z Y) : η z Y = ν₁ Y + μ z (s Y) - ν₁ (n (s Y)) := rfl
  refine ⟨η,?_,hz,c o,hc o,h₀ o,fun i z X ↦ ?_⟩
  · ext Y
    rw [hz,hμ,LieHom.comp_apply,add_sub_cancel_right]
  rw [hc',hz]
  abel

end Langlands.HarishChandra.Parabolic
