import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic

/-!
# Closed range of the original continuous equivariant maps

Topological irreducibility means the literal condition that every closed
invariant complex linear subspace of the original normed space is zero
or the whole space. A nonzero eigenvalue of the original composition FL
identifies the range of F with an actual closed eigenspace. The original
Banach-space topology gives a continuous inverse on this same range.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- Original continuous equivariant maps in both directions and an actual
nonzero eigenvalue of their composition make the forward map injective
with closed range. Only topological irreducibility is used.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem closed_range_intertwiner_of_composite_nonzero_eigenvalue
    {G V U : Type*} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (π : ContRepresentation ℂ G V) (σ : ContRepresentation ℂ G U)
    (hirr : ∀ S : Submodule ℂ V, IsClosed (S : Set V) →
      (∀ (g : G) (v : V), v ∈ S → π g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (F : V →L[ℂ] U) (L : U →L[ℂ] V)
    (hF : ∀ (g : G) (v : V), F (π g v) = σ g (F v))
    (hL : ∀ (g : G) (u : U), L (σ g u) = π g (L u))
    (λ : ℂ) (hλ : λ ≠ 0)
    (hEigen : Module.End.HasEigenvalue (F.comp L).toLinearMap λ) :
    Function.Injective F ∧ IsClosed (Set.range F) ∧
      ∃ e : V ≃L[ℂ] F.range, ∀ v : V, (e v : U) = F v := by
  classical
  let A := F.comp L - λ • ContinuousLinearMap.id ℂ U
  let E : Submodule ℂ U := A.ker
  have hEclosed : IsClosed (E : Set U) := A.isClosed_ker
  have hEmem (y : U) : y ∈ E ↔ F (L y) = λ • y := by
    change F (L y) - λ • y = 0 ↔ _
    exact sub_eq_zero
  have hEσ (g : G) (y : U) (hy : y ∈ E) : σ g y ∈ E := by
    apply (hEmem _).mpr
    rw [hL, hF, (hEmem y).mp hy, map_smul]
  have hErange : E ≤ F.toLinearMap.range := by
    intro y hy
    refine ⟨λ⁻¹ • L y, ?_⟩
    rw [map_smul, (hEmem y).mp hy, smul_smul, inv_mul_cancel₀ hλ, one_smul]
  obtain ⟨y, hy⟩ := hEigen.exists_hasEigenvector
  have hyne : y ≠ 0 := hy.2
  have hyeq : F (L y) = λ • y := Module.End.mem_eigenspace_iff.mp hy.1
  have hyE : y ∈ E := (hEmem y).mpr hyeq
  obtain ⟨x, hFx⟩ := hErange hyE
  let T := E.comap F.toLinearMap
  have hTclosed : IsClosed (T : Set V) := hEclosed.preimage F.continuous
  have hTπ (g : G) (v : V) (hv : v ∈ T) : π g v ∈ T := by
    change F (π g v) ∈ E
    rw [hF]
    exact hEσ g (F v) hv
  have hTne : T ≠ ⊥ := by
    intro hzero
    have hx : x ∈ T := by
      change F x ∈ E
      rw [hFx]
      exact hyE
    have hxzero : x = 0 := by simpa only [hzero, Submodule.mem_bot] using hx
    apply hyne
    rw [← hFx, hxzero, map_zero]
  have hTtop : T = ⊤ := (hirr T hTclosed hTπ).resolve_left hTne
  have hrange : F.toLinearMap.range = E := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v ∈ T := hTtop ▸ Submodule.mem_top
      exact hv
    · exact hErange
  have hclosed : IsClosed (Set.range F) := by
    change IsClosed (F.toLinearMap.range : Set U)
    rw [hrange]
    exact hEclosed
  have hkernelInvariant (g : G) (v : V) (hv : v ∈ F.ker) : π g v ∈ F.ker := by
    change F (π g v) = 0
    rw [hF, show F v = 0 from hv, map_zero]
  have hkernel : F.ker = ⊥ := by
    apply (hirr F.ker F.isClosed_ker hkernelInvariant).resolve_right
    intro htop
    have hxzero : F x = 0 := by
      have hx : x ∈ F.ker := htop ▸ Submodule.mem_top
      exact hx
    exact hyne (hFx.symm.trans hxzero)
  have hinjective : Function.Injective F := LinearMap.ker_eq_bot.mp hkernel
  exact ⟨hinjective, hclosed, F.equivRange hinjective hclosed, fun _ ↦ rfl⟩

end Langlands.RealCoveringGroups
