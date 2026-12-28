import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactForm
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirDifference
import Mathlib.Algebra.Module.BigOperators

/-! # Compact invariance of the Casimir -/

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

/-- The sum of the squares of endomorphisms is orthogonally invariant.

Blueprint: harish_chandra.orthogonal_casimir
-/
theorem orthogonal_sum {U : ι → ι → ℂ}
    (hU : ∀ j l, (∑ i, U i j * U i l) = if j = l then 1 else 0)
    (Y : ι → Module.End ℂ V) (w : V) :
    (∑ i, ∑ j, U i j • Y j (∑ l, U i l • Y l w)) = ∑ j, Y j (Y j w) := by
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hU]
  simp

/-- The negative sum of squares commutes with the entire compact action.

Blueprint: harish_chandra.orthogonal_casimir
-/
theorem IsCompactForm.laplacian_map (hz : IsCompactForm P z) (h : IsGKModule P ρ σ)
    (k : K) (x : V) :
    ρ k (laplacian (fun i ↦ σ (P.embedding (z i))) x) =
      laplacian (fun i ↦ σ (P.embedding (z i))) (ρ k x) := by
  obtain ⟨U,hU,ha⟩ := hz.orthogonal k
  let Y (i : ι) := σ (P.embedding (z i))
  have he (i : ι) (v : V) : ρ k (Y i v) = ∑ j, U i j • Y j (ρ k v) := by
    simp only [Y,h.2.1,ha,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  change ρ k (laplacian Y x) = laplacian Y (ρ k x)
  simp only [laplacian,LinearMap.neg_apply,LinearMap.sum_apply,Module.End.mul_apply]
  rw [map_neg,map_sum]
  simp only [he,orthogonal_sum hU]

end Langlands.HarishChandra.Casimir
