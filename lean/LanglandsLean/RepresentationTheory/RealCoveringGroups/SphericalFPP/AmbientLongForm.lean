import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CanonicalFPP
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.MatrixRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.ReducedWordDomain

/-! # FPP from the original compact multiplicity long form

The original long standard operator and the admitted Section 13
factorization are used on the full multiplicity space. Only the simple
Cartan restrictions are required, and no condition is imposed on the
other compact weights. This belongs to task 11 of the fixed inventory.
-/

noncomputable section

open RootPairing TauCeti Matrix
open scoped ComplexOrder

namespace Langlands.RealCoveringGroups

variable {ι X Y n M : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup M] [Module ℂ M]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] (b : P.Base)

local notation "R[" S "," z "]" =>
  LinearMap.toMatrix' (normalizedWeylFactor (Matrix.toLin' S) z)

/-- The original long form has a negative direction whenever a simple
coroot pairing of its real dominant Hermitian parameter exceeds one.
The hypotheses numbered 13 are precisely the admitted adjoint identity
and length-additive standard-intertwiner factorization. The hypothesis
hQ is the separately proved Cartan restriction of the rank-one operator.
The simple comparisons are required only at nonnegative real arguments;
all reduced-word evaluations are proved to belong to that ordinary domain. -/
theorem original_long_form_fpp_obstruction
    (ρ : P.weylGroup →* Matrix n n ℂ)
    (j : X →ₗ[ℝ] (n → ℂ)) (hj : Function.Injective j)
    (hρj : ∀ w x, ρ w *ᵥ j x = j (w • x))
    (J : (n → ℂ) →ₗ[ℂ] M) (hJ : Function.Injective J)
    (c : InnerProductSpace.Core ℂ M)
    (hmetric : ∀ x y, c.inner (J x) (J y) = star x ⬝ᵥ y)
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i))
    (Q : b.support → ℂ → Module.End ℂ M)
    (hQ : ∀ i (z : ℝ), 0 ≤ z → ∀ x, Q i (z : ℂ) (J x) =
      J (R[ρ (RootPairing.weylGroup.ofIdx P i),(z : ℂ)] *ᵥ x))
    (T : X → Module.End ℂ M)
    (h13_adjoint : ∀ q, (∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i)) →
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
    ¬ ∀ x, 0 ≤ c.inner x (T ν x) := by
  classical
  obtain ⟨l₀, hl₀, hlen₀⟩ := exists_word_length_eq_inversion_count P b w₀
  have hlen₀' : l₀.length = (inversions P b (wordProd P b l₀)).ncard := by rwa [hl₀]
  let A (q : X) : Matrix n n ℂ :=
    ((reducedWeylFactors P b l₀).map (fun f ↦
      R[ρ (RootPairing.weylGroup.ofIdx P f.1),
        ((P.toLinearMap q (P.coroot f.2) : ℝ) : ℂ)])).prod
  have hdecomp (uL lL : List b.support)
      (hprod : wordProd P b uL * wordProd P b lL = w₀)
      (hu : uL.length = (inversions P b (wordProd P b uL)).ncard)
      (hl : lL.length = (inversions P b (wordProd P b lL)).ncard)
      (hlen : uL.length + lL.length = (inversions P b w₀).ncard)
      (q : X) (hq : ∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i)) (x : n → ℂ) :
      T q (J x) = J (
        (((reducedWeylFactors P b uL).map (fun f ↦
          R[ρ (RootPairing.weylGroup.ofIdx P f.1),
            ((P.toLinearMap q (P.coroot
              (P.weylGroupToPerm (wordProd P b lL)⁻¹ f.2)) : ℝ) : ℂ)])).prod *
        ((reducedWeylFactors P b lL).map (fun f ↦
          R[ρ (RootPairing.weylGroup.ofIdx P f.1),
            ((P.toLinearMap q (P.coroot f.2) : ℝ) : ℂ)])).prod) *ᵥ x) := by
    have hU (f : b.support × ι) (hf : f ∈ reducedWeylFactors P b uL) :
        0 ≤ P.toLinearMap q (P.coroot (P.weylGroupToPerm (wordProd P b lL)⁻¹ f.2)) :=
      nonneg_coroot_argument_of_reduced_product P b uL lL
        (by rw [hprod]; exact hlen.symm) q hq f hf
    have hL (f : b.support × ι) (hf : f ∈ reducedWeylFactors P b lL) :
        0 ≤ P.toLinearMap q (P.coroot f.2) :=
      nonneg_coroot_pairing_of_positive P b q hq
        (reducedWeylFactors_mem_inversions P b lL hl.symm f hf).1
    rw [h13_12 uL lL hprod hu hl hlen q hq, Module.End.mul_apply]
    rw [matrix_list_operator_on_embedding J _ _ _ (fun f hf ↦ hQ f.1 _ (hL f hf)) x]
    rw [matrix_list_operator_on_embedding J _ _ _ (fun f hf ↦ hQ f.1 _ (hU f hf))]
    rw [Matrix.mulVec_mulVec]
  have hTA (q : X) (hq : ∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i))
      (x : n → ℂ) : T q (J x) = J (A q *ᵥ x) := by
    have h := hdecomp l₀ [] (by simpa using hl₀) hlen₀' (by simp)
      (by simpa using hlen₀) q hq x
    simpa [A, reducedWeylFactors] using h
  have hH (q : X) (hq : ∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i))
      (hop : w₀ • q = -q) : (A q).IsHermitian :=
    isHermitian_matrix_of_original_form J c hmetric (T q) (A q) (hTA q hq)
      (h13_adjoint q hq hop)
  have hfactor (uL lL : List b.support)
      (hprod : wordProd P b uL * wordProd P b lL = w₀)
      (hu : uL.length = (inversions P b (wordProd P b uL)).ncard)
      (hl : lL.length = (inversions P b (wordProd P b lL)).ncard)
      (hlen : uL.length + lL.length = (inversions P b w₀).ncard)
      (q : X) (hq : ∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i)) :
      A q =
        ((reducedWeylFactors P b uL).map (fun f ↦
          R[ρ (RootPairing.weylGroup.ofIdx P f.1),
            ((P.toLinearMap q (P.coroot
              (P.weylGroupToPerm (wordProd P b lL)⁻¹ f.2)) : ℝ) : ℂ)])).prod *
        ((reducedWeylFactors P b lL).map (fun f ↦
          R[ρ (RootPairing.weylGroup.ofIdx P f.1),
            ((P.toLinearMap q (P.coroot f.2) : ℝ) : ℂ)])).prod :=
    matrix_eq_of_original_restriction J hJ (T q) _ _ (hTA q hq)
      (hdecomp uL lL hprod hu hl hlen q hq)
  intro hp
  exact (canonical_cartan_fpp_obstruction P b ρ j hj hρj w₀ hw₀ A hH hfactor ν hdom hopp hbad)
    (posSemidef_matrix_of_original_form J c hmetric (T ν) (A ν) (hTA ν hdom)
      (h13_adjoint ν hdom hopp) hp)

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.original_long_form_fpp_obstruction
