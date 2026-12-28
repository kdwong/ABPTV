import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.OrbitMaximum
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling

/-! # A commuting maximum for the split directions -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  (M : CompactRealForm P.group Z)

variable [HasCentralRadical ℂ g]

omit [Fintype J] in
/-- The differential vanishes only at commuting points.

Blueprint: harish_chandra.cartan_critical
-/
theorem cartan_critical
    (s : Submodule ℂ g)
    (hs : ∀ X, ∃ Y W, W ∈ s ∧ X = P.embedding Y + W)
    (ho : ∀ x ∈ s, ∀ Z, killingForm ℂ g x (P.embedding Z) = 0)
    (hC : ∀ x ∈ s, ∀ y ∈ s, ∃ Z, ⁅x,y⁆ = P.embedding Z)
    (hZ : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    {H y : g} (hH : H ∈ s) (hy : y ∈ s)
    (hk : ∀ j, killingForm ℂ g H ⁅P.embedding (Z j),y⁆ = 0) : ⁅y,H⁆ = 0 := by
  have := P.finite
  have hb : ⁅y,H⁆ ∈ derivedSeries ℂ g 1 := by
    rw [derivedSeries_def,derivedSeriesOfIdeal_succ,derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top H)
  have hz : Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)) ≤
      LinearMap.ker (killingForm ℂ g ⁅y,H⁆) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    change killingForm ℂ g ⁅y,H⁆ (P.embedding (Z j)) = 0
    rw [killingForm,LieModule.traceForm_comm,← LieModule.traceForm_apply_lie_apply,
      LieModule.traceForm_comm]
    exact hk j
  apply Osborne.derived_separation _ hb
  intro X
  obtain ⟨U,W,hW,rfl⟩ := hs X
  obtain ⟨Y,hY⟩ := hC y hy H hH
  rw [map_add,LinearMap.add_apply,show killingForm ℂ g W ⁅y,H⁆ = 0 by rw [hY,ho W hW],add_zero]
  rw [killingForm,LieModule.traceForm_comm]
  exact hz (hZ U)

/-- The real maximum of the Killing form occurs at a commuting translate.

Blueprint: harish_chandra.cartan_critical
-/
theorem CompactRealForm.commuting_maximum
    (s : Submodule ℂ g)
    (hs : ∀ X, ∃ Y W, W ∈ s ∧ X = P.embedding Y + W)
    (ho : ∀ x ∈ s, ∀ Z, killingForm ℂ g x (P.embedding Z) = 0)
    (hC : ∀ x ∈ s, ∀ y ∈ s, ∃ Z, ⁅x,y⁆ = P.embedding Z)
    (hZ : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (a H : g) (hH : H ∈ s)
    (ha : ∀ k, P.adjoint (M.a k)⁻¹ a ∈ s)
    (hr : ∀ k j, (killingForm ℂ g H ⁅P.embedding (Z j),P.adjoint (M.a k)⁻¹ a⁆).im = 0) :
    ∃ k : M.L, (∀ l, (killingForm ℂ g H (P.adjoint (M.a l)⁻¹ a)).re ≤
      (killingForm ℂ g H (P.adjoint (M.a k)⁻¹ a)).re) ∧ ⁅P.adjoint (M.a k)⁻¹ a,H⁆ = 0 := by
  obtain ⟨k,hk,hZ'⟩ := M.orbit_maximum (killingForm ℂ g H) a
  exact ⟨k,hk,cartan_critical s hs ho hC hZ hH (ha k)
    (fun j ↦ Complex.ext (hZ' j) (hr k j))⟩

end Langlands.HarishChandra.Jacquet
