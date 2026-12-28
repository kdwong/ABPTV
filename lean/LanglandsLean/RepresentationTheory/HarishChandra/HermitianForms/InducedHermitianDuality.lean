import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianTwist
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianTransport
import LanglandsLean.RepresentationTheory.HarishChandra.Families.ConjugateFamilies
import LanglandsLean.RepresentationTheory.HarishChandra.Families.CanonicalCompactFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComparisonInduction

/-! # Hermitian duality for normalized parabolic induction -/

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
  (A : Splitting e p)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "Iη" => (induction A.r η π δ P e.i A.j)

set_option maxHeartbeats 2600000 in
/-- The ordinary Hermitian parameter is the negative conjugate of the inducing
parameter. The parabolic stays fixed.

Blueprint: harish_chandra.induced_hermitian_duality
-/
theorem Splitting.induced_hermitian_duality
    (M : Jacquet.CompactRealForm P.group Z) (hs : Q.group.Dense s)
    (he : ∀ a, ∃ k, M.a k = e.i (s a))
    (hu : ∀ k, ∀ X ∈ U, ∃ B ∈ Y, ∃ c : J → ℝ,
      P.adjoint (M.a k) X = A.j B + ∑ t, (c t : ℂ) • P.embedding (Z t))
    (hy : ∀ X ∈ Y, A.r X ∈ R)
    (hr : ∀ X ∈ Y, conj (halfTrace A.r X) = halfTrace A.r X)
    (hc : ∀ X ∈ Y, conj (η (A.r X)) = -ν (A.r X))
    (hν : ∀ h X, ν (Q.adjoint h X) = ν X) (hν₀ : ∀ X, ν (Q.embedding X) = 0)
    (hη : ∀ h X, η (Q.adjoint h X) = η X) (hη₀ : ∀ X, η (Q.embedding X) = 0)
    (hτ : IsGKModule Q τ d) (hadm : Q.group.FiniteMultiplicities τ)
    (hπ : IsGKModule Q π δ)
    {D : F ≃ₗ⋆[ℂ] (finitePart τ.dual).toSubmodule}
    (hD : IsHermitianDuality s R τ d π δ D) :
    ∃ T : (Iη).obj ≃ₗ⋆[ℂ] (finitePart (I).compact.dual).toSubmodule,
      IsHermitianDuality M.a U (I).compact (I).differential (Iη).compact (Iη).differential T := by
  have hf := A.canonical_family hπ hη hη₀
  have hg := A.canonical_family (ν := dualCharacter ν) (contragredient hτ)
    (fun h X ↦ congrArg Neg.neg (hν h X)) (fun X ↦ (congrArg Neg.neg (hν₀ X)).trans neg_zero)
  obtain ⟨S,hk,hl,_⟩ := hf.real_conjugate_equiv hg () () M hs he hu hπ.1 (contragredient hτ).1
    D hD.compact_action (fun X hx ↦ hD.twisted_action hτ A.r η ν (hy X hx) (hr X hx) (hc X hx))
  obtain ⟨a⟩ := A.dual_equiv ν hτ hν hν₀ hadm
  rw [← GK.joint_eq] at a
  exact ⟨_,IsHermitianDuality.of_equiv (I).compatible S hk hl a⟩

end Langlands.HarishChandra.Parabolic
