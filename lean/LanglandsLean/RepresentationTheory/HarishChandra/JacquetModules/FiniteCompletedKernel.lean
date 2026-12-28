import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.GradedLayers
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.ComponentPolynomial
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteQuotientSpectrum
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.FiniteTorsion

/-! # Finite dimensionality of the kernel of a grading polynomial -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {N : Set (End ℂ V)} {S : Finset ℝ}
  (ha : ∀ n, power N n ≤ (power N n).comap A)
  (hN : ∀ Y ∈ N, ∃ c ∈ S, ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v)
  {ε : ℝ} (hε : 0 < ε) (hS : ∀ c ∈ S, ε ≤ c)

include hN hε hS

set_option maxHeartbeats 860000 in
/-- Every polynomial kernel in a positively graded completion
injects into a single finite truncation.

Blueprint: harish_chandra.finite_completed_kernel
-/
theorem finite_completed_kernel [Module.Finite ℂ (Submodule.span ℂ N)]
    [Module.Finite ℂ (V ⧸ power N 1)] {d : Polynomial ℂ} (hd : d ≠ 0) :
    Module.Finite ℂ (LinearMap.ker (aeval (completedGrading ha) d)) := by
  obtain ⟨p,hp,hp'⟩ := quotient_polynomial (U := power N 1) (A := A) (fun _ hx ↦ ha 1 hx)
  obtain ⟨m,hm⟩ := coprime_layers hN hS hp' hε hp hd
  have : Module.Finite ℂ (V ⧸ power N m) :=
    Submodule.finite_dualAnnihilator_iff.mp (finite_torsion N m)
  let D := LinearMap.ker (aeval (completedGrading ha) d)
  let T := (component N m).comp D.subtype
  apply Module.Finite.of_injective T
  have h₀ (v : D) (hv : T v = 0) : v = 0 := by
    apply Subtype.ext
    change component N m v.val = 0 at hv
    have hl (j) (hj : m ≤ j) : component N j v.val = 0 := by
      induction j, hj using Nat.le_induction with
      | base => exact hv
      | succ j hj ih =>
        obtain ⟨q,hc,hq⟩ := hm j hj
        exact component_zero_step ha (LinearMap.mem_ker.mp v.property) hc hq ih
    refine ext fun j ↦ ?_
    change component N j v.val = component N j 0
    rw [map_zero]
    rcases le_total j m with hj|hj
    · rw [← compatible v.val hj,hv,map_zero]
    exact hl j hj
  intro v w he
  apply sub_eq_zero.mp
  apply h₀
  rw [map_sub,he,sub_self]

end Langlands.HarishChandra.Jacquet
