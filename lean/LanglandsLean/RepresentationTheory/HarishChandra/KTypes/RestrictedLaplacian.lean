import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactForm
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSpectralForms
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferentiation

/-! # The compact Casimir restricted to a finite submodule -/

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
variable [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "C₀" => laplacian (fun i ↦ σ (P.embedding (z i)))

/-- Real restriction of the compact Casimir on a stable subspace.

Blueprint: harish_chandra.restricted_laplacian
-/
theorem laplacian_submodule (z : ι → P.group.Lie)
    (h : IsGKModule P ρ σ) (U : Subrepresentation ρ)
    [Module.Finite ℂ U.toSubmodule] (x : U.toSubmodule) :
    (laplacian (fun i ↦ (compactDifferential (finite_rational h.1 U)
      (z i)).restrictScalars ℝ) x).val =
      laplacian (fun i ↦ σ (P.embedding (z i))) x.val := by
  simp only [laplacian,LinearMap.neg_apply,LinearMap.sum_apply,Module.End.mul_apply,
    LinearMap.restrictScalars_apply]
  rw [← Submodule.subtype_apply, map_neg, map_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by
    rw [Submodule.subtype_apply, restricted_differential h,restricted_differential h])

/-- Every nonzero finite compact submodule contains an eigenvector of real eigenvalue.

Blueprint: harish_chandra.restricted_laplacian
-/
theorem IsCompactForm.real_eigenvector (hz : IsCompactForm.{v,_,_,_} P z)
    (h : IsGKModule P ρ σ) (U : Subrepresentation ρ)
    [Module.Finite ℂ U.toSubmodule] {x : U.toSubmodule} (hx : x ≠ 0) :
    ∃ r : ℝ, ∃ v ∈ U, v ≠ 0 ∧ C₀ v = (r : ℂ) • v := by
  have := Module.Finite.trans (R := ℝ) ℂ U.toSubmodule
  obtain ⟨B,hB⟩ := hz.positive U.toSubmodule (finite_rational h.1 U)
  obtain ⟨q,hq⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℝ x).mp hx)
  obtain ⟨s,f,he,_,hs,_⟩ := spectral_forms (Z := fun i ↦
    (compactDifferential (finite_rational h.1 U) (z i)).restrictScalars ℝ) B hB q
  have hn : s.Nonempty := by
    by_contra! h
    apply hq
    rw [he,h,Finset.sum_empty,LinearMap.zero_apply]
  obtain ⟨r,hr⟩ := hn
  obtain ⟨w,hw,hew⟩ := hs r hr
  refine ⟨r,w.val,w.property,fun e ↦ hw (Subtype.ext e),?_⟩
  rw [← laplacian_submodule z h U w, hew]
  exact (IsScalarTower.algebraMap_smul ℂ r w.val).symm

end Langlands.HarishChandra.Casimir
