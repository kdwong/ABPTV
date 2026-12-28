import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SpectralProduct
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.IntegralSquares
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.BoundedFrequencies
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CompactEnlargement
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.RestrictedLaplacian
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.OrthogonalCasimir
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirSublevel

/-! # Annihilation of a whole compact spectral subspace -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped Classical

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
variable {P : HarishChandraPair K g} {z : ι → P.group.Lie}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000 in
/-- The polynomial depends on the bound and the chosen direction only.

Blueprint: harish_chandra.sublevel_annihilator
-/
theorem IsCompactForm.sublevel_annihilator (hz : IsCompactForm.{v,_,_,_} P z)
    (h : IsGKModule P ρ σ) (b : ℝ) {Y : P.group.Lie}
    (hY : IsIntegralDirection P.group Y) (t : ι → ℝ) (ht : Y = ∑ i, (t i : ℂ) • z i) :
    ∃ L : List ℝ, sublevel (fun i ↦ σ (P.embedding (z i))) b ≤
      LinearMap.ker (quadraticProduct (σ (P.embedding Y)) L) := by
  let : Module ℝ V := Module.restrictScalars ℝ ℂ V
  let : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
  obtain ⟨L,hL⟩ := finite_squares ((∑ i, |t i|) * Real.sqrt b)
  refine ⟨L,iSup_le fun c ↦ iSup_le fun hc x hx ↦ ?_⟩
  let C := laplacian (fun i ↦ σ (P.embedding (z i)))
  let S := C.eigenspace (c : ℂ)
  have hs (k : K) : S ≤ S.comap (ρ k) := by
    intro w hw
    change ρ k w ∈ C.eigenspace (c : ℂ)
    rw [Module.End.mem_eigenspace_iff]
    have he : C w = (c : ℂ) • w := Module.End.mem_eigenspace_iff.mp hw
    exact (hz.laplacian_map h k w).symm.trans (by rw [he,map_smul])
  obtain ⟨U,hx',hu,hfin⟩ := finite_enlargement h.1.1 hs
    (show Submodule.span ℂ {x} ≤ S from Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) (by infer_instance)
  have := Module.Finite.trans (R := ℝ) ℂ U.toSubmodule
  let j := U.toSubmodule.subtype.restrictScalars ℝ
  let w : U.toSubmodule := ⟨x,hx' (Submodule.mem_span_singleton_self x)⟩
  let D := compactDifferential (finite_rational h.1 U)
  let Z (i) := (D (z i)).restrictScalars ℝ
  let T := (D Y).restrictScalars ℝ
  have he (y : U.toSubmodule) : laplacian Z y = c • y := by
    apply Subtype.ext
    rw [laplacian_submodule z h U y]
    have hh : C y.val = (c : ℂ) • y.val := Module.End.mem_eigenspace_iff.mp (hu y.property)
    exact hh.trans (IsScalarTower.algebraMap_smul ℂ c y.val)
  have hT (y) : T y = ∑ i, t i • Z i y := by
    simp only [T,ht,map_sum,map_smul,LinearMap.restrictScalars_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,Z]
    exact Finset.sum_congr rfl fun i _ ↦ IsScalarTower.algebraMap_smul ℂ (t i) _
  have hint (r : ℝ) (hr : 0 ≤ r) (y) (hy : y ≠ 0) (hey : T (T y) = -r • y) :
      ∃ n : ℤ, Real.sqrt r = (n : ℝ) := by
    apply hY.square_coefficient (compactDifferential_spec (finite_rational h.1 U) Y) hr y hy
    exact hey.trans (by
      rw [neg_smul,neg_smul]
      exact congrArg Neg.neg (IsScalarTower.algebraMap_smul ℂ r y).symm)
  obtain ⟨B,hB⟩ := hz.positive U.toSubmodule (finite_rational h.1 U)
  have hq := spectral_product B hB he hc T t hT hint L hL w
  have hj (u) : j (T u) = σ (P.embedding Y) (j u) := restricted_differential h U Y u
  have hh := quadraticProduct_map T _ j hj L w
  rw [hq,map_zero] at hh
  exact hh.symm

end Langlands.HarishChandra.Casimir
