import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ReversingCharacter
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ReversingParabolic
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.WeylInductionEquiv

/-! # Change of inducing parameter under reversal of the grading -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] PairInduction.additive

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {π : Representation ℂ H F} {δ : l →ₗ⁅ℂ⁆ End ℂ F}

set_option maxHeartbeats 2350000 in
/-- A compact element reversing the grading and an isomorphism on the Levi
suffice to identify opposite induction with induction at the new parameter.

Blueprint: harish_chandra.reversing_induction
-/
theorem Opposite.reversing_induction
    (ho : Opposite A B a)
    (hs : ∀ x, P.adjoint x (e.b a) = e.b a → ∃ h, x = e.i h)
    {k : K} (hk : P.adjoint k (e.b a) = -e.b a)
    (ν : LieCharacter ℂ l) (hν : ∀ h X, ν (Q.adjoint h X) = ν X)
    (hν₀ : ∀ Z, ν (Q.embedding Z) = 0)
    (D : E ≃ₗ[ℂ] F)
    (hK : ∀ h h', k * e.i h * k⁻¹ = e.i h' → ∀ v, D (τ h' v) = π h (D v))
    (hL : ∀ X Y, P.adjoint k (e.b X) = e.b Y → ∀ v, D (d Y v) = δ X (D v)) :
    ∃ η : LieCharacter ℂ l, (∀ X Y, P.adjoint k (e.b X) = e.b Y → η X = ν Y) ∧
      (∀ h X, η (Q.adjoint h X) = η X) ∧ (∀ Z, η (Q.embedding Z) = 0) ∧
      ∃ T : Representation.Equiv (induction B.r ν τ d P e.i B.j).obj.ρ
          (induction A.r η π δ P e.i A.j).obj.ρ, ∀ v,
        compact_evaluation P e.i A.j A.r η π δ (T v) =
          D (compact_evaluation P e.i B.j B.r ν τ d
            ((induction B.r ν τ d P e.i B.j).compact k v)) := by
  obtain ⟨b,hb⟩ := ho.reversing_compact_levi hs hk
  obtain ⟨u,f,hf,hu,hr⟩ := ho.reversing_parabolic hk
  let η : LieCharacter ℂ l := ν.comp f.toLieHom
  obtain ⟨hη,hη₀⟩ := A.conjugate_character k b f.toLieHom hb hf ν hν hν₀
  refine ⟨η,fun X Y h ↦ congrArg ν (e.faithful ((hf X).symm.trans h)),hη,hη₀,?_⟩
  exact weyl_induction_equiv (τ := τ) (d := d) (π := π) (δ := δ) A B ν η
    k b u f.toLieHom f.injective hb hu hr (fun _ ↦ rfl) D
    (fun h ↦ hK h _ (hb h)) (fun X ↦ hL X _ (hf X))

end Langlands.HarishChandra.Parabolic
