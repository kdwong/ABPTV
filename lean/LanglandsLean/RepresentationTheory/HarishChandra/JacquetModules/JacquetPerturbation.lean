import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompletedActions
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CommutingFinite
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PositivePerturbation
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PositiveKernel

/-! # The fixed locally finite subspace for commuting positive gradings -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [AddCommGroup V] [Module ℂ V] (σ : g →ₗ⁅ℂ⁆ End ℂ V)
  {N : Set g} {a b : g} (h : PositivePerturbation N a b)

/-- A boundary grading acts on the Jacquet space for a regular grading.

Blueprint: harish_chandra.jacquet_perturbation
-/
def PositivePerturbation.wallAction :
    End ℂ (finiteJacquet (positive_stable σ h.interior)) :=
  (completedGrading (h.stable σ)).restrict (p := finiteJacquet (positive_stable σ h.interior))
    fun v hv ↦ by
      obtain ⟨p,hp,hv⟩ := hv
      refine ⟨p,hp,?_⟩
      have he := completed_commute (h.stable σ) (positive_stable σ h.interior)
        (h.actions_commute σ)
      rw [← polynomial_intertwine (T := completedGrading (h.stable σ))
        (A := completedGrading (positive_stable σ h.interior))
        (B := completedGrading (positive_stable σ h.interior)) he, hv, map_zero]

/-- The locally finite part is the same for commuting positive gradings.

Blueprint: harish_chandra.jacquet_perturbation
-/
theorem finiteJacquet_eq [Module.Finite ℂ (V ⧸ power (σ '' N) 1)]
    (ha : ∀ Y ∈ N, ∃ c : ℝ, 0 < c ∧ ⁅a,Y⁆ = (c : ℂ) • Y)
    (hb : ∀ Y ∈ N, ∃ c : ℝ, 0 < c ∧ ⁅b,Y⁆ = (c : ℂ) • Y)
    (hc : ⁅a,b⁆ = 0) :
    finiteJacquet (positive_stable σ ha) = finiteJacquet (positive_stable σ hb) := by
  have he (x) : σ a (σ b x) = σ b (σ a x) := by
    have h := σ.map_lie a b
    rw [hc,map_zero,Ring.lie_def] at h
    exact LinearMap.congr_fun (sub_eq_zero.mp h.symm) x
  exact finiteFor_eq_of_commute
    (completed_commute (positive_stable σ ha) (positive_stable σ hb) he)
    (positive_kernel σ ha) (positive_kernel σ hb)

/-- The regular Jacquet module remains fixed under every positive perturbation.

Blueprint: harish_chandra.jacquet_perturbation
-/
theorem PositivePerturbation.finite_eq [Module.Finite ℂ (V ⧸ power (σ '' N) 1)]
    {t : ℝ} (ht : 0 < t) :
    finiteJacquet (positive_stable σ (h.positive ht)) =
      finiteJacquet (positive_stable σ h.interior) := by
  exact finiteJacquet_eq σ (h.positive ht) h.interior
    (by rw [add_lie,h.commute,smul_lie,lie_self,smul_zero,add_zero])

end Langlands.HarishChandra.Jacquet
