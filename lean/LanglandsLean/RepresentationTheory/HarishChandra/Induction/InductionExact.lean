import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducedMorphisms
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactValues
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation

/-! # Exactness of normalized induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {K H g p l E F W : Type*} [Group K] [Group H]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup W] [Module ℂ W]
  (P : HarishChandraPair K g) (i : H →* K) (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l)
  (ν : LieCharacter ℂ l) {M : HarishChandraPair H l}
  {η : Representation ℂ H E} {τ : Representation ℂ H F} {π : Representation ℂ H W}
  {d : l →ₗ⁅ℂ⁆ Module.End ℂ E} {e : l →ₗ⁅ℂ⁆ Module.End ℂ F} {a : l →ₗ⁅ℂ⁆ Module.End ℂ W}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

local notation "X" => (induction r ν η d P i j)
local notation "Y₀" => (induction r ν τ e P i j)
local notation "q₀" => (compact_evaluation P i j r ν η d)
local notation "q₁" => (compact_evaluation P i j r ν τ e)

/-- The induced morphism for two normalized inductions.

Blueprint: harish_chandra.induction_exact
-/
def inducedHom (f : Hom η d τ e) : IntertwiningMap (X).obj.ρ (Y₀).obj.ρ :=
  PairInduction.map P (inclusion i j) (twistHom r ν f)

/-- Evaluation of this morphism applies the Levi morphism.

Blueprint: harish_chandra.induction_exact
-/
theorem inducedHom_apply (f : Hom η d τ e) (v : (X).obj) :
    q₁ (inducedHom P i j r ν f v) = f (q₀ v) :=
  PairInduction.evaluation_map P (inclusion i j) (twistHom r ν f) v

/-- A surjection of Levi modules induces a surjection.

Blueprint: harish_chandra.induction_exact
-/
theorem inducedHom_surjective (h : IsGKModule M η d)
    (φ : P.group.Coord →ₐ[ℂ] M.group.Coord)
    (hi : ∀ k a, M.group.point k (φ a) = P.group.point (i k) a)
    (hs : ∀ A, ∃ Y Z, A = j Y + P.embedding Z)
    (ha : ∀ Y Z, j Y = P.embedding Z → ∃ A, r Y = M.embedding A ∧
      ν (r Y) + halfTrace r Y = 0 ∧ ∀ f, M.group.tangent A (φ f) = P.group.tangent Z f)
    (hc : ∀ k Y, ∃ W, j W = P.adjoint (i k) (j Y) ∧ r W = M.adjoint k (r Y) ∧
      ν (r W) + halfTrace r W = ν (r Y) + halfTrace r Y)
    (f : Hom η d τ e) (hf : Function.Surjective f) :
    Function.Surjective (inducedHom P i j r ν f) := by
  obtain ⟨b, hb⟩ := exists_intertwining_lift_of_semisimple (h.1.semisimple M.reductive)
    (Hom.group f) hf q₁
  intro v
  have he := compact_section (Y₀).compatible i η b.toLinearMap
    (fun k u ↦ b.isIntertwining _ _ k u) v
  obtain ⟨x, hx⟩ := compact_values P i j r ν η d h φ hi hs ha hc _ he
  refine ⟨x, sub_eq_zero.mp (compact_evaluation_separates P i j r ν τ e hs _ ?_)⟩
  intro k
  rw [map_sub, map_sub, sub_eq_zero]
  have ha' : (Y₀).compact k (inducedHom P i j r ν f x) =
      inducedHom P i j r ν f ((X).compact k x) :=
    ((inducedHom P i j r ν f).isIntertwining _ _ (FreeMonoid.of (.inl k)) x).symm
  rw [ha', inducedHom_apply, hx]
  exact hb _

/-- Normalized parabolic induction preserves the full short exact sequence.

Blueprint: harish_chandra.induction_exact
-/
theorem induction_exact (h : IsGKModule M τ e)
    (φ : P.group.Coord →ₐ[ℂ] M.group.Coord)
    (hi : ∀ k a, M.group.point k (φ a) = P.group.point (i k) a)
    (hs : ∀ A, ∃ Y Z, A = j Y + P.embedding Z)
    (ha : ∀ Y Z, j Y = P.embedding Z → ∃ A, r Y = M.embedding A ∧
      ν (r Y) + halfTrace r Y = 0 ∧ ∀ f, M.group.tangent A (φ f) = P.group.tangent Z f)
    (hc : ∀ k Y, ∃ W, j W = P.adjoint (i k) (j Y) ∧ r W = M.adjoint k (r Y) ∧
      ν (r W) + halfTrace r W = ν (r Y) + halfTrace r Y)
    (f : Hom η d τ e) (u : Hom τ e π a)
    (hf : Function.Injective f) (he : Function.Exact f u) (hu : Function.Surjective u) :
    Function.Injective (inducedHom P i j r ν f) ∧
    Function.Exact (inducedHom P i j r ν f) (inducedHom P i j r ν u) ∧
    Function.Surjective (inducedHom P i j r ν u) :=
  ⟨PairInduction.map_injective P (inclusion i j) (twistHom r ν f) hf,
    PairInduction.map_exact P (inclusion i j) (twistHom r ν f) (twistHom r ν u) hf he,
    inducedHom_surjective P i j r ν h φ hi hs ha hc u hu⟩

end Langlands.HarishChandra.Parabolic
