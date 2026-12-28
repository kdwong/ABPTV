import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicTraces

/-! # Opposite half traces on the common Levi -/

noncomputable section

open LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q l g : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]

/-- The two half traces have opposite signs on the Levi. The direct sum
of the first parabolic and the second nilradical is the whole Lie algebra.

Blueprint: harish_chandra.opposite_traces
-/
theorem halfTrace_opposite (j : p →ₗ⁅ℂ⁆ g) (j' : q →ₗ⁅ℂ⁆ g)
    (r : p →ₗ⁅ℂ⁆ l) (r' : q →ₗ⁅ℂ⁆ l) (t : l →ₗ⁅ℂ⁆ p) (t' : l →ₗ⁅ℂ⁆ q)
    (ht : ∀ Z, r (t Z) = Z) (hj : ∀ Z, j (t Z) = j' (t' Z))
    (e : (p × r'.ker) ≃ₗ[ℂ] g) (he : ∀ A (B : r'.ker), e (A,B) = j A + j' B.val)
    (hg : ∀ X, LinearMap.trace ℂ g (ad ℂ g X) = 0)
    (hl : ∀ Z, LinearMap.trace ℂ l (ad ℂ l Z) = 0) (Z : l) :
    halfTrace r' (t' Z) = -halfTrace r (t Z) := by
  let i := j'.toLinearMap.comp r'.ker.toSubmodule.subtype
  let a := (LinearMap.fst ℂ p r'.ker).comp e.symm.toLinearMap
  let b := (LinearMap.snd ℂ p r'.ker).comp e.symm.toLinearMap
  have hs (X : g) : X = j (a X) + i (b X) :=
    (e.apply_symm_apply X).symm.trans (he _ _)
  have ha (A : p) : a (j A) = A := by
    have hx : j A = e (A,0) := by rw [he]; change j A = j A + j' 0; simp
    rw [hx]
    exact congrArg Prod.fst (e.symm_apply_apply (A, 0))
  have hb (B : r'.ker) : b (i B) = B := by
    have hx : i B = e (0,B) := by rw [he, map_zero, zero_add]; rfl
    rw [hx]
    exact congrArg Prod.snd (e.symm_apply_apply (0,B))
  have : Module.Finite ℂ p := Module.Finite.of_surjective a (fun A ↦ ⟨_, ha A⟩)
  have : Module.Finite ℂ r'.ker := Module.Finite.of_surjective b (fun B ↦ ⟨_, hb B⟩)
  have hu : a.comp ((ad ℂ g (j (t Z))).comp j.toLinearMap) = ad ℂ p (t Z) := by
    refine LinearMap.ext fun A ↦ ?_
    change a ⁅j (t Z), j A⁆ = _
    rw [← j.map_lie, ha]
    rfl
  have hv : b.comp ((ad ℂ g (j (t Z))).comp i) = LieModule.toEnd ℂ q r'.ker (t' Z) := by
    refine LinearMap.ext fun B ↦ ?_
    change b ⁅j (t Z), j' B.val⁆ = _
    rw [hj, ← j'.map_lie]
    exact hb (LieModule.toEnd ℂ q r'.ker (t' Z) B)
  have h := trace_decomposition j.toLinearMap i a b hs (ad ℂ g (j (t Z)))
  rw [hg, hu, hv, trace_parabolic r t ht hl] at h
  have hz : LinearMap.trace ℂ r'.ker (LieModule.toEnd ℂ q r'.ker (t' Z)) =
      -(2 * halfTrace r (t Z)) := eq_neg_of_add_eq_zero_right h.symm
  change (1 / 2 : ℂ) * LinearMap.trace ℂ r'.ker (LieModule.toEnd ℂ q r'.ker (t' Z)) = _
  rw [hz]
  ring

end Langlands.HarishChandra.Parabolic
