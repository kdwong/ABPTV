import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeWeights
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Restriction of the split weights and the positive subspace to a Levi -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {V I : Type*} [AddCommGroup V] [Module ℝ V]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {l : Type*} [LieRing l] [LieAlgebra ℂ l] {j : l →ₗ⁅ℂ⁆ g}

set_option maxHeartbeats 1500000 in
/-- Semisimplicity in the smaller algebra gives the reverse inclusion.

Blueprint: harish_chandra.positive_preimage
-/
theorem positive_preimage [Module.Finite ℂ l] (hj : Function.Injective j)
    {A : l} (ha : (ad ℂ l A).IsSemisimple) (Y : l) :
    j Y ∈ positivePart (j A) ↔ Y ∈ positivePart A := by
  refine ⟨fun hy ↦ ?_,positivePart_map j⟩
  let T := ad ℂ g (j A)
  let S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = (r : ℂ)}
  let U := ⨆ z ∈ S, T.eigenspace z
  let W := ⨆ z ∈ Sᶜ, T.eigenspace z
  have hd : Disjoint U W :=
    T.eigenspaces_iSupIndep.disjoint_biSup_biSup disjoint_compl_right
  have hu : positivePart (j A) ≤ U := by
    refine Submodule.span_le.mpr ?_
    rintro X ⟨r,hr,he⟩
    exact Submodule.mem_iSup_of_mem (r : ℂ) (Submodule.mem_iSup_of_mem
      (show (r : ℂ) ∈ S from ⟨r,hr,rfl⟩) (End.mem_eigenspace_iff.mpr he))
  have ht : ⊤ ≤ positivePart A ⊔ W.comap j.toLinearMap := by
    rw [← ha.iSup_eigenspace_eq_top]
    refine iSup_le fun z X hx ↦ ?_
    have he : ⁅A,X⁆ = z • X := End.mem_eigenspace_iff.mp hx
    by_cases hz : z ∈ S
    · obtain ⟨r,hr,rfl⟩ := hz
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨r,hr,he⟩)
    apply Submodule.mem_sup_right
    change j X ∈ W
    exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem
      (show z ∈ Sᶜ from hz) (End.mem_eigenspace_iff.mpr (by
        change ⁅j A,j X⁆ = z • j X
        rw [← j.map_lie,he,map_smul])))
  obtain ⟨u,hu',w,hw,rfl⟩ := Submodule.mem_sup.mp (ht (show Y ∈ ⊤ from Submodule.mem_top))
  rw [map_add] at hy
  have h₀ : j w = 0 := Submodule.disjoint_def.mp hd _
    (hu ((Submodule.add_mem_iff_right _ (positivePart_map j hu')).mp hy)) hw
  rwa [hj (h₀.trans (map_zero j).symm),add_zero]

/-- The simultaneous weights restrict to any centralizer of a split direction.

Blueprint: harish_chandra.positive_preimage
-/
theorem HasRelativeWeights.restrict_centralizer (h : HasRelativeWeights D γ)
    {J : V →ₗ[ℝ] l} (hj : Function.Injective j) (hD : ∀ v, j (J v) = D v)
    {z : V} (hl : ∀ X : g, ⁅D z,X⁆ = 0 ↔ ∃ Y, j Y = X) : HasRelativeWeights J γ := by
  let U := Submodule.span ℂ {Y : l | ∃ f : Dual ℝ V,
    (f = 0 ∨ ∃ i, ∃ c : ℝ, c ≠ 0 ∧ f = c • γ i) ∧ ∀ v, ⁅J v,Y⁆ = (f v : ℂ) • Y}
  have ht : ∀ X : g, ⁅D z,X⁆ = 0 → X ∈ U.map j.toLinearMap := by
    apply h.centralizer_le z
    intro X f hf hX hz
    obtain ⟨Y,rfl⟩ := (hl X).mp (by rw [hX,hz,Complex.ofReal_zero,zero_smul])
    exact ⟨Y,Submodule.subset_span ⟨f,hf,fun v ↦ hj (by rw [j.map_lie,hD,hX,map_smul])⟩,rfl⟩
  intro Y _
  obtain ⟨Y',hY,he⟩ := ht (j Y) ((hl _).mpr ⟨Y,rfl⟩)
  exact (hj he) ▸ hY

end Langlands.HarishChandra.Parabolic
