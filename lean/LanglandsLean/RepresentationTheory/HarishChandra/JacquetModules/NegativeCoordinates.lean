import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.BigOperators

/-! # Signed coordinate functionals on a quotient -/

noncomputable section

open Module
open scoped ComplexConjugate

namespace Langlands.HarishChandra

variable {V J : Type*} [AddCommGroup V] [Module ℂ V] [Fintype J]
  (U : Submodule ℂ V) (Z : J → V)

/-- Coordinates of the negative of the quotient map in a given basis.

Blueprint: harish_chandra.negative_coordinates
-/
theorem negative_coordinates (hs : ∀ X, ∃ c : J → ℂ, X + ∑ j, c j • Z j ∈ U)
    (hi : ∀ c : J → ℂ, ∑ j, c j • Z j ∈ U → c = 0) :
    ∃ r : J → Dual ℂ V, ∀ X (c : J → ℂ),
      X + ∑ j, c j • Z j ∈ U ↔ ∀ j, r j X = c j := by
  choose a ha using hs
  have hu (X) (c : J → ℂ) (hc : X + ∑ j, c j • Z j ∈ U) : a X = c := by
    apply sub_eq_zero.mp
    apply hi
    simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
    simpa only [add_sub_add_left_eq_sub] using U.sub_mem (ha X) hc
  have hp (X Y : V) : a (X+Y) = a X + a Y := by
    apply hu
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    rw [add_add_add_comm]
    exact U.add_mem (ha X) (ha Y)
  have hm (z : ℂ) (X : V) : a (z • X) = z • a X := by
    apply hu
    simp only [Pi.smul_apply,smul_eq_mul,← smul_smul,← Finset.smul_sum,← smul_add]
    exact U.smul_mem _ (ha X)
  let r (j : J) : Dual ℂ V :=
    { toFun := fun X ↦ a X j
      map_add' := fun X Y ↦ congrFun (hp X Y) j
      map_smul' := fun z X ↦ congrFun (hm z X) j }
  refine ⟨r,fun X c ↦ ⟨fun h j ↦ congrFun (hu X c h) j,fun h ↦ ?_⟩⟩
  rw [← (show a X = c from funext h)]
  exact ha X

/-- Reality follows from uniqueness of the quotient coordinates.

Blueprint: harish_chandra.negative_coordinates
-/
theorem negative_coordinates_real {r : J → Dual ℂ V}
    (hr : ∀ X (c : J → ℂ), X + ∑ j, c j • Z j ∈ U ↔ ∀ j, r j X = c j)
    {S : V →ₗ⋆[ℂ] V} (hs : ∀ X ∈ U, S X ∈ U) (hz : ∀ j, S (Z j) = Z j)
    {X : V} (hx : S X = X) (j : J) : (r j X).im = 0 := by
  have h := hs _ ((hr X (fun i ↦ r i X)).mpr (fun _ ↦ rfl))
  simp only [map_add,map_sum,map_smulₛₗ,hx,hz] at h
  have hc : r j X = conj (r j X) := (hr X (fun i ↦ conj (r i X))).mp h j
  exact Complex.conj_eq_iff_im.mp hc.symm

end Langlands.HarishChandra
