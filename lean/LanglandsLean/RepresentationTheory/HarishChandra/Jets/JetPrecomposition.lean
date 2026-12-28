import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetScalars
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetTrace

/-! # The right action on linear maps by precomposition -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Jet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L E V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {D D' : L →ₗ⁅ℂ⁆ End ℂ V} {q : V →ₗ[ℂ] E} {B : L →ₗ[ℂ] Dual ℂ L}

/-- Precomposition on maps with values in the inducing space.

Blueprint: harish_chandra.jet_precomposition
-/
abbrev precomposition (E : Type*) [AddCommGroup E] [Module ℂ E] :
    End ℂ V →ₗ[ℂ] End ℂ (V →ₗ[ℂ] E) :=
  (LinearMap.llcomp ℂ V V E).flip

set_option quotPrecheck false
local notation "S" => ((precomposition E).comp D.toLinearMap)
local notation "M" => (D'.toLinearMap - D.toLinearMap)
local notation "T" => ((precomposition E).comp M)

/-- The right action has the negative sign in its bracket.

Blueprint: harish_chandra.jet_precomposition
-/
theorem precomposition_bracket (X Y : L) (u : V →ₗ[ℂ] E) :
    S X (S Y u) - S Y (S X u) = -S ⁅X,Y⁆ u := by
  refine LinearMap.ext fun v ↦ ?_
  change u (D Y (D X v)) - u (D X (D Y v)) = -u (D ⁅X,Y⁆ v)
  rw [D.map_lie]
  change _ = -u (D X (D Y v) - D Y (D X v))
  rw [map_sub,neg_sub]

variable (R : Submodule ℂ (End ℂ V)) (ht : ∀ X, (D'.toLinearMap - D.toLinearMap) X ∈ R)
  (hr : ∀ A ∈ R, ∃ c : ℂ, ∀ v, q (A v) = c • q v)
  (hd : ∀ A ∈ R, ∀ X, ⁅D X,A⁆ ∈ R)

include ht hr hd

/-- Multipliers on the compact realization act on derivatives by precomposition.

Blueprint: harish_chandra.jet_precomposition
-/
theorem precomposition_space :
    let J := R.map (precomposition E)
    (∀ X, T X ∈ J) ∧ (∀ A ∈ J, ∃ c : ℂ, A q = c • q) ∧
    ∀ A ∈ J, ∀ X, A * S X - S X * A ∈ J := by
  refine ⟨fun X ↦ ⟨_,ht X,rfl⟩,?_,?_⟩
  · rintro _ ⟨A,ha,rfl⟩
    obtain ⟨c,hc⟩ := hr _ ha
    exact ⟨c,LinearMap.ext hc⟩
  · rintro _ ⟨A,ha,rfl⟩ X
    refine ⟨_,hd _ ha X,LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_⟩
    exact map_sub u (D X (A v)) (A (D X v))

/-- The affine action on linear maps into the inducing module.

Blueprint: harish_chandra.jet_precomposition
-/
theorem precomposition_action (hc : ∀ X Y v, M X (M Y v) = M Y (M X v))
    (hq : ∀ X v, q (M X v) = 0)
    (hb : ∀ X Y v, q (D Y (M X v)) = B Y X • q v) : IsAffineAction S T q B := by
  obtain ⟨h₁,h₂,h₃⟩ := precomposition_space (D' := D') R ht hr hd
  refine IsAffineAction.of_multipliers precomposition_bracket ?_ ?_
    (fun X ↦ LinearMap.ext (hq X)) (fun X Y ↦ LinearMap.ext (hb X Y)) _ h₁ h₂ h₃
  · have he : S + T = (precomposition E).comp D'.toLinearMap := by
      rw [LinearMap.comp_sub]
      abel
    rw [he]
    exact precomposition_bracket
  · exact fun X Y u ↦ LinearMap.ext fun v ↦ congrArg u (hc Y X v)

end Langlands.HarishChandra.Jet
