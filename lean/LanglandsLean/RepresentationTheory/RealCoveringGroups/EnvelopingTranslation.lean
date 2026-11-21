import Mathlib.Data.Complex.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic

/-!
# Translation and filtered lifting in the universal enveloping algebra

Translation by a Lie character acts trivially on the associated graded
algebra. A subalgebra containing the image of an algebra homomorphism
is its image if each filtered element lifts modulo the preceding degree.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- Translation by a Lie character preserves the leading PBW term. -/
theorem exists_enveloping_translation (δ : g →ₗ⁅ℂ⁆ ℂ) :
    ∃ T : U ≃ₐ[ℂ] U,
      (∀ X : g, T (ι X) = ι X + algebraMap ℂ U (δ X)) ∧
      ∀ (k : ℕ) (u : U), u ∈ pbwFiltration ℂ g k →
        T u - u ∈ pbwFiltrationPrevious ℂ g k := by
  have hcentral (s : ℂ) (u : U) : ⁅algebraMap ℂ U s, u⁆ = 0 :=
    sub_eq_zero.mpr (Algebra.commutes s u)
  have hcentral' (s : ℂ) (u : U) : ⁅u, algebraMap ℂ U s⁆ = 0 := by
    rw [← lie_skew, hcentral, neg_zero]
  let L (s : ℂ) : g →ₗ⁅ℂ⁆ U :=
    { (ι : g →ₗ⁅ℂ⁆ U).toLinearMap + (Algebra.linearMap ℂ U).comp (s • δ.toLinearMap) with
      map_lie' := by
        intro X Y
        change ι ⁅X, Y⁆ + algebraMap ℂ U (s * δ ⁅X, Y⁆) =
          ⁅ι X + algebraMap ℂ U (s * δ X), ι Y + algebraMap ℂ U (s * δ Y)⁆
        have hd : δ ⁅X, Y⁆ = 0 := by
          rw [LieHom.map_lie]
          exact sub_eq_zero.mpr (mul_comm _ _)
        simp only [hd, mul_zero, map_zero, add_zero, add_lie, lie_add, hcentral, hcentral',
          ← LieHom.map_lie] }
  let σ (s : ℂ) := UniversalEnvelopingAlgebra.lift ℂ (L s)
  have hσ (s : ℂ) (X : g) : σ s (ι X) = ι X + algebraMap ℂ U (s * δ X) :=
    UniversalEnvelopingAlgebra.lift_ι_apply _ _ X
  have hinv (s : ℂ) : (σ s).comp (σ (-s)) = AlgHom.id ℂ U := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change σ s (σ (-s) (ι X)) = ι X
    rw [hσ (-s), map_add, hσ s, AlgHom.commutes, add_assoc, ← map_add]
    simp
  let T := AlgEquiv.ofAlgHom (σ 1) (σ (-1)) (hinv 1) (by simpa only [neg_neg] using hinv (-1))
  have hT (X : g) : T (ι X) = ι X + algebraMap ℂ U (δ X) := by
    change σ 1 (ι X) = _
    rw [hσ, one_mul]
  refine ⟨T, hT, fun k u hu ↦ ?_⟩
  let D : U →ₗ[ℂ] U := T.toLinearEquiv.toLinearMap - LinearMap.id
  have hmon : Monotone (pbwFiltrationPrevious ℂ g) := by
    intro a b hab
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => exact (Nat.not_succ_le_zero _ hab).elim
      | succ b => exact pbwFiltration_mono ℂ g (Nat.le_of_succ_le_succ hab)
  have hle : pbwFiltration ℂ g k ≤ (pbwFiltrationPrevious ℂ g k).comap D := by
    apply (pbwFiltration_le_iff ℂ g).mpr
    intro l hl
    change T ((l.map ⇑ι).prod) - (l.map ⇑ι).prod ∈ pbwFiltrationPrevious ℂ g k
    rw [map_list_prod, List.map_map]
    apply hmon hl
    have hw := prod_map_sub_prod_map_mem_pbwFiltrationPrevious ℂ g l
      (f := T ∘ ι) (g := ⇑ι) (n := fun _ ↦ 1) (fun X _ ↦ ?_) (fun X _ ↦ ?_)
    · simpa using hw
    · rw [Function.comp_apply, hT]
      exact (pbwFiltration ℂ g 1).add_mem (ι_mem_pbwFiltration_one ℂ g X)
        (algebraMap_mem_pbwFiltration ℂ g (δ X) 1)
    · rw [Function.comp_apply, hT, add_sub_cancel_left, pbwFiltrationPrevious_succ]
      exact algebraMap_mem_pbwFiltration ℂ g (δ X) 0
  exact hle hu

/-- Lifts modulo the preceding PBW step give surjectivity onto the indicated
subalgebra. -/
theorem range_eq_of_pbw_leading_lifts
    {A : Type*} [Ring A] [Algebra ℂ A] (φ : A →ₐ[ℂ] U) (B : Subalgebra ℂ U)
    (hφ : φ.range ≤ B)
    (hlift : ∀ (k : ℕ) (u : U), u ∈ B → u ∈ pbwFiltration ℂ g k →
      ∃ a : A, u - φ a ∈ pbwFiltrationPrevious ℂ g k) :
    φ.range = B := by
  refine le_antisymm hφ ?_
  intro u hu
  obtain ⟨k, hk⟩ := exists_mem_pbwFiltration ℂ g u
  induction k generalizing u with
  | zero =>
      obtain ⟨a, ha⟩ := hlift 0 u hu hk
      rw [pbwFiltrationPrevious_zero, Submodule.mem_bot, sub_eq_zero] at ha
      exact ⟨a, ha.symm⟩
  | succ k ih =>
      obtain ⟨a, ha⟩ := hlift (k + 1) u hu hk
      have hb : u - φ a ∈ B := B.sub_mem hu (hφ ⟨a, rfl⟩)
      obtain ⟨b, hb'⟩ := ih hb ha
      refine ⟨b + a, ?_⟩
      change φ (b + a) = u
      rw [map_add]
      change φ b + φ a = u
      have he : φ b = u - φ a := hb'
      rw [he, sub_add_cancel]

end Langlands.RealCoveringGroups
