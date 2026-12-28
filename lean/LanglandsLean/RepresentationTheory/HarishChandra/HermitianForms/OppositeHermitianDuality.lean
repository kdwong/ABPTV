import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ReversingInduction
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InducedHermitianDuality

/-! # Hermitian symmetry on the inducing data and the opposite module -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {L H K p l g E F J : Type*} [Group L] [Group H] [Group K] [Fintype J]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {Z : J → P.group.Lie} {s : L →* H}
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {π : Representation ℂ H F} {δ : l →ₗ⁅ℂ⁆ End ℂ F}
  {U : Set g} {Y : Set p} {R : Set l} {ν η : LieCharacter ℂ l}
  {q : Type*} [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e p} {B : Splitting e q} {a : l}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)

set_option maxHeartbeats 2800000 in
/-- The symmetry is required on the inducing module and on the real
values of the character.

Blueprint: harish_chandra.opposite_hermitian_duality
-/
theorem Opposite.hermitian_duality
    (ho : Opposite A B a)
    (hs : ∀ x, P.adjoint x (e.b a) = e.b a → ∃ h, x = e.i h)
    {k : K} (hk : P.adjoint k (e.b a) = -e.b a)
    (hν : ∀ h X, ν (Q.adjoint h X) = ν X)
    (hν₀ : ∀ Z, ν (Q.embedding Z) = 0)
    (D : E ≃ₗ[ℂ] F)
    (hK : ∀ h h', k * e.i h * k⁻¹ = e.i h' → ∀ v, D (τ h' v) = π h (D v))
    (hL : ∀ X Y, P.adjoint k (e.b X) = e.b Y → ∀ v, D (d Y v) = δ X (D v))
    (hw : ∀ X ∈ R, ∀ Y, P.adjoint k (e.b X) = e.b Y → conj (ν Y) = -ν X)
    (M : Jacquet.CompactRealForm P.group Z) (hd : Q.group.Dense s)
    (he : ∀ a, ∃ k, M.a k = e.i (s a))
    (hu : ∀ k, ∀ X ∈ U, ∃ B ∈ Y, ∃ c : J → ℝ,
      P.adjoint (M.a k) X = A.j B + ∑ t, (c t : ℂ) • P.embedding (Z t))
    (hy : ∀ X ∈ Y, A.r X ∈ R)
    (hr : ∀ X ∈ Y, conj (halfTrace A.r X) = halfTrace A.r X)
    (hτ : IsGKModule Q τ d) (hadm : Q.group.FiniteMultiplicities τ)
    (hπ : IsGKModule Q π δ)
    {D₀ : F ≃ₗ⋆[ℂ] (finitePart τ.dual).toSubmodule}
    (hD : IsHermitianDuality s R τ d π δ D₀) :
    ∃ T : (O).obj ≃ₗ⋆[ℂ] (finitePart (I).compact.dual).toSubmodule,
      IsHermitianDuality M.a U (I).compact (I).differential (O).compact (O).differential T := by
  obtain ⟨η,hη,hη',hη₀,α,_⟩ := ho.reversing_induction hs hk ν hν hν₀ D hK hL
  have hc (X) (hx : X ∈ Y) : conj (η (A.r X)) = -ν (A.r X) := by
    obtain ⟨_,f,hf,_⟩ := ho.reversing_parabolic hk
    rw [hη _ _ (hf _),hw _ (hy X hx) _ (hf _)]
  obtain ⟨T,hT⟩ := A.induced_hermitian_duality M hd he hu hy hr hc hν hν₀ hη' hη₀ hτ hadm hπ hD
  rw [← GK.joint_eq,← GK.joint_eq] at α
  exact ⟨_,hT.transport α⟩

end Langlands.HarishChandra.Parabolic
