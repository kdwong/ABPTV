import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactExtension

/-! # Comparison of compact sections and the algebraic right adjoint -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] CompactInduction.additive PairInduction.additive

variable {H K p l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  (P : HarishChandraPair K g) (i : H →* K) (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l)
  (ν : LieCharacter ℂ l) (τ : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)

set_option quotPrecheck false
local notation "C" => (CompactInduction.space P.group i τ).toSubmodule
local notation "R₀" => (CompactInduction.space P.group i τ).toRepresentation
local notation "ev" => (CompactInduction.evaluation P.group i τ)
local notation "hr" => (CompactInduction.rational P.group i τ)
local notation "D" => (action r ν d)
local notation "M" => (joint τ (action r ν d))
local notation "J" => (inclusion i j)
local notation "I" => (induction r ν τ d P i j)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- The comparison takes a compact section to the unique vector of
normalized algebraic induction having those compact values.

Blueprint: harish_chandra.induction_compact_equiv
-/
theorem compact_equiv (hs : ∀ A, ∃ Y Z, A = j Y + P.embedding Z)
    (ha : ∀ Y Z, j Y = P.embedding Z →
      ∀ v, D Y (ev v) = ev (compactDifferential hr Z v))
    (hc : ∀ k Y, ∃ W, j W = P.adjoint (i k) (j Y) ∧ ∀ x, D W (τ k x) = τ k (D Y x)) :
    ∃ σ : g →ₗ⁅ℂ⁆ Module.End ℂ C, IsGKModule P R₀ σ ∧
      ∃ T : Representation.Equiv (joint R₀ σ) (I).obj.ρ,
        ∀ (v : C) k, PairInduction.evaluation P J M ((I).compact k (T v)) = v.val.val k := by
  obtain ⟨σ, ⟨hσ, he⟩, _⟩ := CompactInduction.existsUnique_action P i τ j D hs ha hc
  let q := CompactInduction.parabolic_evaluation P i τ j D σ he
  let a := PairInduction.lift P J M (relations_joint hσ) q
  have hb : Function.Bijective a :=
    bijective_of_compact hσ i τ j r ν d hs q
      (CompactInduction.separates P.group i τ) (CompactInduction.exists_section P.group i τ)
  refine ⟨σ, hσ, a.ofBijective hb, fun v k ↦ ?_⟩
  have hk : a (R₀ k v) = (I).compact k (a v) :=
    a.isIntertwining _ _ (FreeMonoid.of (.inl k)) v
  change PairInduction.evaluation P J M ((I).compact k (a v)) = v.val.val k
  rw [← hk]
  exact (PairInduction.evaluation_lift P J M (relations_joint hσ) q _).trans
    (CompactInduction.translate P.group i τ k v)

/-- Surjectivity of compact restriction for ordinary normalized induction.

Blueprint: harish_chandra.induction_compact_equiv
-/
theorem full_compact_restriction (hs : ∀ A, ∃ Y Z, A = j Y + P.embedding Z)
    (ha : ∀ Y Z, j Y = P.embedding Z →
      ∀ v, D Y (ev v) = ev (compactDifferential hr Z v))
    (hc : ∀ k Y, ∃ W, j W = P.adjoint (i k) (j Y) ∧ ∀ x, D W (τ k x) = τ k (D Y x))
    (f : K → E) (hf : IsCompactSection P.group i τ f) :
    ∃ v : (I).obj, ∀ k, PairInduction.evaluation P J M ((I).compact k v) = f k := by
  obtain ⟨_, _, T, ht⟩ := compact_equiv P i j r ν τ d hs ha hc
  obtain ⟨v, hv⟩ := CompactInduction.exists_section P.group i τ f hf
  refine ⟨T v, fun k ↦ (ht v k).trans ?_⟩
  exact (CompactInduction.translate P.group i τ k v).symm.trans (hv k)

end Langlands.HarishChandra.Parabolic
