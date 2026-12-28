import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.RegularRefinement
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.DerivedCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneDiagonal

/-! # A triangular matrix for the derived ideal -/

noncomputable section

open LieAlgebra Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u n : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [LieRing n] [LieAlgebra ℂ n] [HasCentralRadical ℂ g]
  {i : u →ₗ⁅ℂ⁆ g} {H Δ : g} {S : Set g} {j : n →ₗ⁅ℂ⁆ g}
  (h : IsRegularRefinement i H Δ S j)

set_option quotPrecheck false
local notation "L₀" => (LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S)

include h in
set_option maxHeartbeats 1500000 in
/-- Simultaneous diagonalization of the centralizer produces the
required matrix modulo the centre.

Blueprint: harish_chandra.refined_coordinates
-/
theorem IsRegularRefinement.coordinates (P : HarishChandraPair K g)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℂ g)
    (he : ∀ X, ⁅Δ,X⁆ = 0 → ∀ l, ∃ c : ℂ, ad ℂ g X (e l) = c • e l) :
    ∃ A : Matrix ι ι g, IsCovariant P A ∧ (∀ k l, k ≠ l → A k l ∈ L₀) ∧
      (∀ k, ⁅Δ,A k k⁆ = 0) ∧
      L₀ ⊔ (center ℂ g).toSubmodule ⊔ Submodule.span ℂ (Set.range fun k ↦ A k k) = ⊤ := by
  have := P.finite
  obtain ⟨A,ha,hm,hb⟩ := derived_coordinates P e
  let L := L₀ ⊔ (center ℂ g).toSubmodule
  have hz : LinearMap.ker (killingForm ℂ g) ≤ L := by
    intro Z hZ
    apply Submodule.mem_sup_right
    change Z ∈ center ℂ g
    rw [← radical_eq_center]
    exact killingCompl_top_le_radical ℂ g ((LieIdeal.mem_killingCompl ℂ g ⊤).mpr fun X _ ↦
      (LieModule.traceForm_comm ℂ g g X Z).trans (LinearMap.congr_fun
        (show killingForm ℂ g Z = 0 from hZ) X))
  have hd (X) (hX : ⁅Δ,X⁆ = 0) (k l) (hne : k ≠ l) :
      LinearMap.toMatrix e e (ad ℂ g X) k l = 0 := by
    obtain ⟨c,hc⟩ := he X hX l
    rw [LinearMap.toMatrix_apply,hc,map_smul,e.repr_self,
      Finsupp.smul_apply,Finsupp.single_eq_of_ne hne,smul_zero]
  obtain ⟨ho,hs⟩ := diagonal_span L hz e A hb
    (fun X hx ↦ hd X (h.orthogonal X (fun Y hy ↦ hx Y (Submodule.mem_sup_left hy))))
  refine ⟨A,ha,?_,?_,hs⟩
  · intro k l hkl
    obtain ⟨Y,hY,Z,hZ,h₀⟩ := Submodule.mem_sup.mp (ho k l hkl)
    have he' : Z ∈ (derivedSeries ℂ g 1).toSubmodule :=
      (Submodule.add_mem_iff_right _ (h.le_derived hY)).mp (h₀.symm ▸ hm k l)
    have hz' : Z ∈ center ℂ g ⊓ derivedSeries ℂ g 1 := ⟨hZ,he'⟩
    rw [TauCeti.center_inf_derivedSeries_eq_bot ℂ g] at hz'
    rw [show Z = 0 from hz',add_zero] at h₀
    exact h₀ ▸ hY
  intro k
  refine derived_separation _ ((derivedSeries ℂ g 1).lie_mem (hm k k)) fun X ↦ ?_
  rw [← LieModule.traceForm_apply_lie_apply ℂ g g X Δ (A k k),hb,
    LieHom.map_lie,LieRing.of_associative_ring_bracket,map_sub,Matrix.sub_apply,
    LinearMap.toMatrix_mul,LinearMap.toMatrix_mul,Matrix.mul_apply,Matrix.mul_apply,sub_eq_zero]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hkl : k = l
  · subst l
    exact mul_comm _ _
  rw [hd Δ (lie_self _) l k (Ne.symm hkl),hd Δ (lie_self _) k l hkl,mul_zero,zero_mul]

end Langlands.HarishChandra.Osborne
