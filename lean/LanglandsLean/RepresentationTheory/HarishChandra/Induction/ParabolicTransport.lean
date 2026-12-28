import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InductionChange
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.HalfTraceChange
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactValues

/-! # Transport of normalized parabolic induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H H' K K' p q l m g g' E E' : Type*}
  [Group H] [Group H'] [Group K] [Group K']
  [LieRing q] [LieAlgebra ℂ q] [LieRing p] [LieAlgebra ℂ p]
  [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  [LieRing g] [LieAlgebra ℂ g] [LieRing g'] [LieAlgebra ℂ g']
  [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {P' : HarishChandraPair K' g'} {Q' : HarishChandraPair H' m} {e' : PairEmbedding Q' P'}
  (A : Splitting e p) (B : Splitting e' q)
  (ν : LieCharacter ℂ l) (ν' : LieCharacter ℂ m)
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {τ' : Representation ℂ H' E'} {d' : m →ₗ⁅ℂ⁆ Module.End ℂ E'}
  (c : PairEmbedding P' P) (c' : PairEmbedding P P')

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν' τ' d' P' e'.i B.j)
local notation "ε₁" => (compact_evaluation P e.i A.j A.r ν τ d)
local notation "ε₂" => (compact_evaluation P' e'.i B.j B.r ν' τ' d')
local notation "θ" => (inclusion c.i c.b)
local notation "π₁" => (joint τ (action A.r ν d))
local notation "π₂" => (joint τ' (action B.r ν' d'))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

/-- Change both parabolic and parameter. The simultaneous intertwiner
is normalized by the given isomorphism of inducing modules at the identity.

Blueprint: harish_chandra.parabolic_transport
-/
theorem transport_induction (hk : ∀ k, c.i (c'.i k) = k) (hg : ∀ X, c.b (c'.b X) = X)
    (b : H' ≃* H) (u : q ≃ₗ⁅ℂ⁆ p) (f : m →ₗ⁅ℂ⁆ l) (hf : Function.Injective f)
    (hb : ∀ h, c.i (e'.i h) = e.i (b h)) (hu : ∀ Y, c.b (B.j Y) = A.j (u Y))
    (hr : ∀ Y, A.r (u Y) = f (B.r Y)) (hν : ∀ X, ν (f X) = ν' X)
    (a : E ≃ₗ[ℂ] E') (ha : ∀ h x, a (τ (b h) x) = τ' h (a x))
    (ha' : ∀ X x, a (d (f X) x) = d' X (a x)) :
    ∃ T : Representation.Equiv ((I).obj.ρ.comp θ) (O).obj.ρ,
      ∀ v, ε₂ (T v) = a (ε₁ v) := by
  let β := FreeMonoid.freeMonoidCongr (Equiv.sumCongr b.toEquiv u.toLinearEquiv.toEquiv)
  have ht := halfTrace_change A.r B.r u (fun Y ↦ by
    rw [hr]
    exact ⟨fun h ↦ hf (h.trans (map_zero f).symm), fun h ↦ by rw [h,map_zero]⟩)
  have hj : (θ).comp (inclusion e'.i B.j) = (inclusion e.i A.j).comp β.toMonoidHom := by
    apply FreeMonoid.hom_eq
    rintro (k|Y)
    · exact congrArg (fun h ↦ FreeMonoid.of (.inl h : K ⊕ g)) (hb k)
    exact congrArg (fun Z ↦ FreeMonoid.of (.inr Z : K ⊕ g)) (hu Y)
  have he (t) (x : E) : a (π₁ (β t) x) = π₂ t (a x) := by
    induction t using FreeMonoid.inductionOn generalizing x with
    | one => simp only [map_one,Module.End.one_apply]
    | mul s t hs ht => rw [map_mul,map_mul,map_mul,Module.End.mul_apply,
        Module.End.mul_apply,hs,ht]
    | of y =>
      cases y with
      | inl k => exact ha k x
      | inr Y =>
        change a (d (A.r (u Y)) x + (ν (A.r (u Y)) + halfTrace A.r (u Y)) • x) =
          d' (B.r Y) (a x) + (ν' (B.r Y) + halfTrace B.r Y) • a x
        rw [hr,ht,hν,map_add,map_smul,ha']
  obtain ⟨T,hT⟩ := PairInduction.change_equiv (j := inclusion e.i A.j)
    (j' := inclusion e'.i B.j) (τ := π₁) (τ' := π₂) c c' (c.inverse_words c' hk hg)
    (c'.inverse_words c (fun k ↦ c.injective (hk _)) (fun X ↦ c.faithful (hg _)))
    β (DFunLike.congr_fun hj) a he
  refine ⟨T,fun v ↦ ?_⟩
  have h := hT 1 v
  rw [map_one,map_one,map_one,Module.End.one_apply,Module.End.one_apply] at h
  exact h

end Langlands.HarishChandra.Parabolic
