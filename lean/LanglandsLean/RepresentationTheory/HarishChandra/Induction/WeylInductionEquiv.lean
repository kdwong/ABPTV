import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ParabolicTransport
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.InnerAction

/-! # Conjugate data give equivalent normalized inductions -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p q l g E F : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {π : Representation ℂ H F} {δ : l →ₗ⁅ℂ⁆ End ℂ F}
  (A : Splitting e p) (B : Splitting e q) (ν η : LieCharacter ℂ l)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "O" => (induction B.r ν τ d P e.i B.j)
local notation "Iη" => (induction A.r η π δ P e.i A.j)

set_option maxHeartbeats 2000000 in
/-- The compact representative and the isomorphism on the inducing space
determine the change of parabolic and character.

Blueprint: harish_chandra.weyl_induction_equiv
-/
theorem weyl_induction_equiv
    (k : K) (b : H ≃* H) (u : p ≃ₗ⁅ℂ⁆ q) (f : l →ₗ⁅ℂ⁆ l) (hf : Function.Injective f)
    (hb : ∀ h, k * e.i h * k⁻¹ = e.i (b h))
    (hu : ∀ Y, P.adjoint k (A.j Y) = B.j (u Y))
    (hr : ∀ Y, B.r (u Y) = f (A.r Y)) (hc : ∀ X, ν (f X) = η X)
    (a : E ≃ₗ[ℂ] F) (ha : ∀ h x, a (τ (b h) x) = π h (a x))
    (ha' : ∀ X x, a (d (f X) x) = δ X (a x)) :
    ∃ T : Representation.Equiv (O).obj.ρ (Iη).obj.ρ, ∀ v,
      compact_evaluation P e.i A.j A.r η π δ (T v) =
        a (compact_evaluation P e.i B.j B.r ν τ d ((O).compact k v)) := by
  let c := PairEmbedding.inner P k
  let c' := PairEmbedding.inner P k⁻¹
  have hk (x) : c.i (c'.i x) = x := by
    change k * (k⁻¹ * x * (k⁻¹)⁻¹) * k⁻¹ = x
    rw [inv_inv,← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]
  have hg (X) : c.b (c'.b X) = X := by
    change P.adjoint k (P.adjoint k⁻¹ X) = X
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  obtain ⟨S,hS⟩ := (O).inner_equiv k
  obtain ⟨T,hT⟩ := transport_induction (τ := τ) (d := d) (τ' := π) (d' := δ)
    B A ν η c c' hk hg b u f hf hb hu hr hc a ha ha'
  refine ⟨S.trans T,fun x ↦ ?_⟩
  exact (hT (S x)).trans (congrArg (fun y ↦ a (compact_evaluation P e.i B.j B.r ν τ d y)) (hS x))

end Langlands.HarishChandra.Parabolic
