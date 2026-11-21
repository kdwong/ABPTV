import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import Mathlib.Algebra.Lie.Killing

/-! # Centralizing the complement of an ideal in the derived algebra -/

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasCentralRadical ℝ L]

set_option backward.isDefEq.respectTransparency false in
/-- Within the derived algebra of a reductive Lie algebra, the centralizer
of the Killing orthogonal complement of an ideal is the ideal itself.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem mem_derivedIdeal_of_lie_killingCompl_eq_zero
    (I : LieIdeal ℝ (derivedSeries ℝ L 1))
    (X : derivedSeries ℝ L 1)
    (hX : ∀ Y ∈ I.killingCompl, ⁅X, Y⁆ = 0) : X ∈ I := by
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let J := I.killingCompl
  have hc : IsCompl I J := I.isCompl_killingCompl
  have hsup : X ∈ I.toSubmodule ⊔ J.toSubmodule := by
    rw [(LieSubmodule.isCompl_toSubmodule.mpr hc).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hsup
  have hcross (u v : D) (hu : u ∈ I) (hv : v ∈ J) : ⁅u, v⁆ = 0 := by
    have hmem : ⁅u, v⁆ ∈ I ⊓ J :=
      ⟨lie_mem_left ℝ D I u v hu, lie_mem_right ℝ D J u v hv⟩
    rw [hc.disjoint.eq_bot] at hmem
    exact (LieSubmodule.mem_bot _).mp hmem
  have hyJ (v : D) (hv : v ∈ J) : ⁅y, v⁆ = 0 := by
    have h := hX v hv
    rw [← hxy, add_lie, hcross x v hx hv, zero_add] at h
    exact h
  have hyD (v : D) : ⁅v, y⁆ = 0 := by
    have hv : v ∈ I.toSubmodule ⊔ J.toSubmodule := by
      rw [(LieSubmodule.isCompl_toSubmodule.mpr hc).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    rw [add_lie, hcross u y hu hy, ← lie_skew z y, hyJ z hz, neg_zero, add_zero]
  have hcenter : y ∈ center ℝ D :=
    (mem_maxTrivSubmodule ℝ D D y).mpr hyD
  rw [center_eq_bot] at hcenter
  rw [(LieSubmodule.mem_bot _).mp hcenter, add_zero] at hxy
  exact hxy ▸ hx

set_option backward.isDefEq.respectTransparency false in
/-- In a reductive Lie algebra, the centralizer of the complementary
derived ideal is contained in the sum of the original ideal and the center.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem mem_center_sup_derivedIdeal_of_lie_killingCompl_eq_zero
    (I : LieIdeal ℝ (derivedSeries ℝ L 1)) (X : L)
    (hX : ∀ Y : I.killingCompl, ⁅X, (Y.val : L)⁆ = 0) :
    X ∈ (center ℝ L).toSubmodule ⊔
      (I.toLieSubalgebra.map (derivedSeries ℝ L 1).incl).toSubmodule := by
  let D := derivedSeries ℝ L 1
  have hsum : (center ℝ L).toSubmodule ⊔ D.toSubmodule = ⊤ :=
    (LieSubmodule.isCompl_toSubmodule.mpr isCompl_center_derivedSeries).sup_eq_top
  obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.mp
    (show X ∈ (center ℝ L).toSubmodule ⊔ D.toSubmodule from hsum.symm ▸ Submodule.mem_top)
  have hD : (⟨d, hd⟩ : D) ∈ I := by
    apply mem_derivedIdeal_of_lie_killingCompl_eq_zero I
    intro Y hY
    apply Subtype.ext
    change ⁅d, (Y : L)⁆ = 0
    have hz' : ⁅z, (Y : L)⁆ = 0 := by
      rw [← lie_skew, (mem_maxTrivSubmodule ℝ L L z).mp hz _, neg_zero]
    have h := hX ⟨Y, hY⟩
    change ⁅z + d, (Y : L)⁆ = 0 at h
    rwa [add_lie, hz', zero_add] at h
  exact Submodule.mem_sup.mpr ⟨z, hz, d, ⟨⟨d, hd⟩, hD, rfl⟩, rfl⟩

end Langlands.RealCoveringGroups
