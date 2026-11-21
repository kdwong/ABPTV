import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalStagesEvaluation
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Borel coefficients for normalized induction in stages -/

noncomputable section

open Representation
open scoped BigOperators Classical

namespace Langlands.RealCoveringGroups

/-- A continuous finite Cartan projection is trivial on a preconnected
subgroup, in particular on a preconnected covering Levi retraction kernel.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem subgroup_le_ker_of_preconnected_discrete
    {B M : Type*} [Group B] [TopologicalSpace B] [Group M] [TopologicalSpace M]
    [DiscreteTopology M] (U : Subgroup B) [PreconnectedSpace U]
    (m : B →* M) (hm : Continuous m) : U ≤ m.ker := by
  intro b hb
  have he : m b = m 1 :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace U)
      (hm.comp continuous_subtype_val) (x := (⟨b, hb⟩ : U)) (y := 1)
  exact he.trans (map_one m)

private theorem monoidHom_eq_of_same_value
    {B T U : Type*} [Group B] [Group T] [Group U]
    (r : B →* T) (f : B →* U) (hker : r.ker ≤ f.ker)
    {b b' : B} (h : r b = r b') : f b = f b' := by
  have hmem : b * b'⁻¹ ∈ r.ker := by
    change r (b * b'⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have he : f (b * b'⁻¹) = 1 := hker hmem
  rw [map_mul, map_inv, mul_inv_eq_one] at he
  exact he

/-- Suppose that the Levi projection of the Borel has kernel contained
in the kernel of the Cartan projection. The original Borel coefficients
are the pullback of the Levi coefficients twisted by the complementary
normalizing character. The value of that character on the Borel is
determined by its values on the compact Cartan, split Cartan, and radical.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem normalizedInducingRepresentation_eq_leviTwist_of_borel_factors
    {B D T M C A V : Type*} [Group B] [Group D] [Group T] [Group M] [Group C]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup V] [Module ℂ V]
    (q : B →* D) (i : D →* B) (hqi : Function.RightInverse i q)
    (r : B →* T) (hqr : q.ker ≤ r.ker)
    (m : B →* M) (logB : B →* Multiplicative A)
    (hm : q.ker ≤ m.ker) (hlog : r.ker ≤ logB.ker)
    (k : C →* B) (a : Multiplicative A →* B)
    (hfactor : ∀ b : B, ∃ c : C, ∃ x : Multiplicative A, r (k c * a x) = r b)
    (hk : ∀ c, logB (k c) = 1) (ha : ∀ x, logB (a x) = x)
    (δ : Representation ℂ M V) (s t : Finset (A →ₗ[ℝ] ℝ)) (hst : Disjoint s t)
    (ν : A →ₗ[ℝ] ℂ) (χ : B →* ℂˣ)
    (hχr : r.ker ≤ χ.ker) (hχk : ∀ c, χ (k c) = 1)
    (hχa : ∀ x, (χ (a x) : ℂ) = Complex.exp (((1 / 2 : ℝ) •
      (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ t, α)) x.toAdd)) :
    normalizedInducingRepresentation m logB δ (s ∪ t) ν =
      scalarCharacterTwist χ
        ((normalizedInducingRepresentation (m.comp i) (logB.comp i) δ s ν).comp q) := by
  have hr (b : B) : r (i (q b)) = r b :=
    monoidHom_eq_of_same_value q r hqr (hqi (q b))
  have hm' : (m.comp i).comp q = m :=
    MonoidHom.ext fun b ↦ monoidHom_eq_of_same_value q m hm (hqi (q b))
  have hl' : (logB.comp i).comp q = logB :=
    MonoidHom.ext fun b ↦ monoidHom_eq_of_same_value r logB hlog (hr b)
  have hχ (b : B) : (χ b : ℂ) = Complex.exp (((1 / 2 : ℝ) •
      (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ t, α)) (logB b).toAdd) := by
    obtain ⟨c, x, hx⟩ := hfactor b
    have he := monoidHom_eq_of_same_value r χ hχr hx
    have hl := monoidHom_eq_of_same_value r logB hlog hx
    rw [map_mul, hχk, one_mul] at he
    rw [map_mul, hk, one_mul, ha] at hl
    rw [← he, hχa, hl]
  have he := normalizedInducingRepresentation_eq_leviTwist q (m.comp i)
    (logB.comp i) δ s t hst ν χ (fun b ↦ by
      change (χ b : ℂ) = Complex.exp (((1 / 2 : ℝ) •
        (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ t, α)) (logB (i (q b))).toAdd)
      rw [monoidHom_eq_of_same_value r logB hlog (hr b)]
      exact hχ b)
  rw [hm', hl'] at he
  exact he

end Langlands.RealCoveringGroups
