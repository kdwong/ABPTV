import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.AmbientLongForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.ReflectionCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms

/-! # The reflection-multiplicity deduction for ABPTV Lemma 14.8

The finite root system is the associated linear type-B root system. The
representation `σ` is the action on the original petite compact multiplicity.
Its identification `e` with the complexified reflection representation is the
precise assertion used from Lemma 12.5. This auxiliary linear-algebra
deduction displays the simple-factor formula, Hermitian symmetry, and
factorization explicitly. In the original principal-series application,
the simple-factor formula follows from Proposition 13.18 and the Hermitian
symmetry follows from Theorem 13.10's original form construction. Neither
comparison is a separate admission. No theta correspondence or coordinate
bound is assumed.

The complexification `ℂ ⊗[ℝ] X` and real scalar restrictions have their usual
meanings. `InnerProductSpace.Core` specifies a positive definite Hermitian form.
-/

noncomputable section

open RootPairing TauCeti Matrix Module
open scoped TensorProduct ComplexOrder

namespace Langlands.RealCoveringGroups

variable {ι X Y M : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] (b : P.Base)

omit [FiniteDimensional ℂ M] in
/-- A Hermitian form that is not nonnegative has a strictly negative real
diagonal value. Thus its failure of nonnegativity cannot be caused by a radical.
-/
theorem exists_negative_direction_of_not_nonnegative
    (c : InnerProductSpace.Core ℂ M) (T : Module.End ℂ M)
    (hT : ∀ x y, c.inner x (T y) = star (c.inner y (T x)))
    (hnot : ¬ ∀ v, 0 ≤ c.inner v (T v)) :
    ∃ v, (c.inner v (T v)).re < 0 := by
  classical
  by_contra! hn
  apply hnot
  intro v
  have him : (c.inner v (T v)).im = 0 := by
    have hh := congrArg Complex.im (hT v v)
    simp only [Complex.star_def, Complex.conj_im] at hh
    linarith
  exact Complex.nonneg_iff.mpr ⟨hn v, him.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The reflection obstruction used in Lemma 14.6 applies to the original
petite multiplicity identified in Lemma 12.5. An isometry is constructed;
it is not an additional hypothesis on that identification.
-/
theorem reflection_multiplicity_fpp_obstruction
    (σ : Representation ℂ P.weylGroup M)
    (e : (ℂ ⊗[ℝ] X) ≃ₗ[ℂ] M)
    (h12_5 : ∀ w v,
      e ((P.weylGroupRootRep w).baseChange ℂ v) = σ w (e v))
    (c : InnerProductSpace.Core ℂ M)
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i))
    (Q : b.support → ℂ → Module.End ℂ M)
    (h13_7_19 : ∀ i (z : ℝ), 0 ≤ z →
      Q i (z : ℂ) = normalizedWeylFactor (σ (RootPairing.weylGroup.ofIdx P i)) (z : ℂ))
    (T : X → Module.End ℂ M)
    (h13_9 : ∀ q, (∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i)) →
      w₀ • q = -q → ∀ x y, c.inner x (T q y) = star (c.inner y (T q x)))
    (h13_12 : ∀ (uL lL : List b.support),
      wordProd P b uL * wordProd P b lL = w₀ →
      uL.length = (inversions P b (wordProd P b uL)).ncard →
      lL.length = (inversions P b (wordProd P b lL)).ncard →
      uL.length + lL.length = (inversions P b w₀).ncard →
      ∀ q, (∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i)) →
      T q =
        ((reducedWeylFactors P b uL).map (fun f ↦
          Q f.1 ((P.toLinearMap q (P.coroot
            (P.weylGroupToPerm (wordProd P b lL)⁻¹ f.2)) : ℝ) : ℂ))).prod *
        ((reducedWeylFactors P b lL).map (fun f ↦
          Q f.1 ((P.toLinearMap q (P.coroot f.2) : ℝ) : ℂ))).prod)
    (ν : X) (hdom : ∀ i : b.support, 0 ≤ P.toLinearMap ν (P.coroot i))
    (hopp : w₀ • ν = -ν) (hbad : ∃ i : b.support, 1 < P.toLinearMap ν (P.coroot i)) :
    ¬ ∀ v, 0 ≤ c.inner v (T ν v) := by
  classical
  obtain ⟨o, ρ, j, hj, hρj, hmetric, _, hnorm⟩ :=
    exists_reflection_orthonormal_coordinates P.weylGroupRootRep e c
  have heq (w : P.weylGroup) :
      (e.conjAlgEquiv ℂ) ((P.weylGroupRootRep w).baseChange ℂ) = σ w := by
    ext v
    change e ((P.weylGroupRootRep w).baseChange ℂ (e.symm v)) = σ w v
    rw [h12_5, e.apply_symm_apply]
  have hQ (i : b.support) (z : ℝ) (hz : 0 ≤ z) (v) :
      Q i (z : ℂ) (o v) = o (LinearMap.toMatrix'
        (normalizedWeylFactor (Matrix.toLin' (ρ (RootPairing.weylGroup.ofIdx P i)))
          (z : ℂ)) *ᵥ v) := by
    rw [h13_7_19 i z hz, hnorm]
    change _ = normalizedWeylFactor
      ((e.conjAlgEquiv ℂ) ((P.weylGroupRootRep _).baseChange ℂ)) _ _
    rw [heq]
  exact original_long_form_fpp_obstruction P b ρ j hj hρj o.toLinearMap o.injective
    c hmetric w₀ hw₀ Q hQ T h13_9 h13_12 ν hdom hopp hbad

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.reflection_multiplicity_fpp_obstruction
#print axioms Langlands.RealCoveringGroups.exists_negative_direction_of_not_nonnegative
