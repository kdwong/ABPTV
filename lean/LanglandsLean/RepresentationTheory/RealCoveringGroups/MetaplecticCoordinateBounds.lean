import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticReflectionBound
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.TypeBCoroots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Coordinates

/-! # ABPTV Lemma 14.8 and its weak endpoint

The original distinguished actions are prescribed. The Section 8 implication
passes from the complex-parameter constituent to its real metaplectic factor.
The reflection identification is the assertion of Lemma 12.5 on that factor.
This auxiliary implication displays the operator comparisons as premises;
the original principal-series application derives the required symmetry
and simple-factor formula from the agreed Section 13 prerequisites. These
comparisons are not additional admitted results. Both signs of the
pseudospherical type are allowed by the same quantified statement. There
is no invocation of Theorem 14.2 or Fact 0(b).
-/

noncomputable section

open RootPairing TauCeti Matrix Module
open scoped TensorProduct ComplexOrder

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "bB[" P "," E "," h "]" =>
  (exists_typeB_simple_coroot_pairings P E h).choose

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι X Y M K L V K₀ L₀ V₀ : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [Group K₀] [LieRing L₀] [LieAlgebra ℝ L₀]
  [AddCommGroup V₀] [Module ℂ V₀] [Module ℝ V₀] [IsScalarTower ℝ ℂ V₀]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced]
  {r : ℕ} (eRoot : Basis (Fin (r + 1)) ℝ X)
  (heB : Set.range P.root = Langlands.RootData.rootSetB eRoot)


variable
    (σ : Representation ℂ P.weylGroup M)
    (e : (ℂ ⊗[ℝ] X) ≃ₗ[ℂ] M)
    (h12_5 : ∀ w v,
      e ((P.weylGroupRootRep w).baseChange ℂ v) = σ w (e v))
    (c : InnerProductSpace.Core ℂ M)
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, (bB[P,eRoot,heB]).IsPos i →
      ¬ (bB[P,eRoot,heB]).IsPos (P.weylGroupToPerm w₀ i))
    (Q : (bB[P,eRoot,heB]).support → ℂ → Module.End ℂ M)
    (h13_7_19 : ∀ i (z : ℝ), 0 ≤ z →
      Q i (z : ℂ) = normalizedWeylFactor (σ (RootPairing.weylGroup.ofIdx P i)) (z : ℂ))
    (T : X → Module.End ℂ M)
    (h13_9 : ∀ q, (∀ i : (bB[P,eRoot,heB]).support, 0 ≤ P.toLinearMap q (P.coroot i)) →
      w₀ • q = -q → ∀ x y, c.inner x (T q y) = star (c.inner y (T q x)))
    (h13_12 : ∀ (uL lL : List (bB[P,eRoot,heB]).support),
      wordProd P bB[P,eRoot,heB] uL * wordProd P bB[P,eRoot,heB] lL = w₀ →
      uL.length = (inversions P bB[P,eRoot,heB] (wordProd P bB[P,eRoot,heB] uL)).ncard →
      lL.length = (inversions P bB[P,eRoot,heB] (wordProd P bB[P,eRoot,heB] lL)).ncard →
      uL.length + lL.length = (inversions P bB[P,eRoot,heB] w₀).ncard →
      ∀ q, (∀ i : (bB[P,eRoot,heB]).support, 0 ≤ P.toLinearMap q (P.coroot i)) →
      T q =
        ((reducedWeylFactors P bB[P,eRoot,heB] uL).map (fun f ↦
          Q f.1 ((P.toLinearMap q (P.coroot
            (P.weylGroupToPerm (wordProd P bB[P,eRoot,heB] lL)⁻¹ f.2)) : ℝ) : ℂ))).prod *
        ((reducedWeylFactors P bB[P,eRoot,heB] lL).map (fun f ↦
          Q f.1 ((P.toLinearMap q (P.coroot f.2) : ℝ) : ℂ))).prod)
    (π : X → Representation ℂ K V) (d : X → L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (h13_10 : ∀ q, (∀ i : (bB[P,eRoot,heB]).support, 0 ≤ P.toLinearMap q (P.coroot i)) →
      IsUnitarizable (π q) (d q) →
      w₀ • q = -q ∧ ∀ v, 0 ≤ c.inner v (T q v))

include h12_5 hw₀ h13_7_19 h13_9 h13_12 h13_10 in
/-- Unitarity of the original real metaplectic constituent forces each
associated type-B simple-coroot pairing to be at most one.
-/
theorem metaplectic_simple_coroot_le (q : X)
    (hdom : ∀ i : (bB[P,eRoot,heB]).support, 0 ≤ P.toLinearMap q (P.coroot i))
    (hu : IsUnitarizable (π q) (d q)) :
    ∀ i : (bB[P,eRoot,heB]).support, P.toLinearMap q (P.coroot i) ≤ 1 := by
  obtain ⟨hopp, hpos⟩ := h13_10 q hdom hu
  intro i
  by_contra hi
  exact reflection_multiplicity_fpp_obstruction P bB[P,eRoot,heB] σ e h12_5 c w₀ hw₀ Q h13_7_19
    T h13_9 h13_12 q hdom hopp ⟨i, lt_of_not_ge hi⟩ hpos

include h12_5 hw₀ h13_7_19 h13_9 h13_12 h13_10 in
/-- Lemma 14.8 for the supplied original complex-parameter constituent and
its real metaplectic factor. The type-B coroot pairings are constructed
from the root set. The Section 8 hypothesis contains no coordinate bound.
-/
theorem lemma148
    (π₀ : Representation ℂ K₀ V₀) (d₀ : L₀ →ₗ⁅ℝ⁆ Module.End ℂ V₀)
    (x : Fin (r + 1) → ℝ)
    (horder : ∀ i : Fin r, x i.succ ≤ x i.castSucc)
    (hnonneg : 0 ≤ x (Fin.last r))
    (h8 : IsUnitarizable π₀ d₀ → ∃ q : X,
      (∀ i, eRoot.equivFun q i = x i) ∧ IsUnitarizable (π q) (d q))
    (hbad : 1 / 2 < x (Fin.last r) ∨ ∃ i : Fin r, 1 < x i.castSucc - x i.succ) :
    ¬ IsUnitarizable π₀ d₀ := by
  classical
  intro hu
  obtain ⟨q, hcoords, hunit⟩ := h8 hu
  let hB := exists_typeB_simple_coroot_pairings P eRoot heB
  let s := hB.choose_spec.choose
  have hpair := hB.choose_spec.choose_spec
  have hdom (β : (bB[P,eRoot,heB]).support) : 0 ≤ P.toLinearMap q (P.coroot β) := by
    rw [← s.symm_apply_apply β]
    refine Fin.lastCases ?_ (fun i ↦ ?_) (s β)
    · rw [hpair.2.2.2, hcoords]
      positivity
    · rw [hpair.2.2.1, hcoords, hcoords]
      exact sub_nonneg.mpr (horder i)
  have hb := metaplectic_simple_coroot_le P eRoot heB σ e h12_5 c w₀ hw₀ Q h13_7_19
    T h13_9 h13_12 π d h13_10 q hdom hunit
  rcases hbad with hlast | ⟨i, hgap⟩
  · have hh := hb (s.symm (Fin.last r))
    rw [hpair.2.2.2, hcoords] at hh
    linarith
  · have hh := hb (s.symm i.castSucc)
    rw [hpair.2.2.1, hcoords, hcoords] at hh
    exact (not_le_of_gt hgap) hh

include h12_5 hw₀ h13_7_19 h13_9 h13_12 h13_10 in
/-- The largest real coordinate has the weak bound m-1/2, where m is the
number of real coordinates. The weaker ambient-rank bound follows as well.
-/
theorem lemma148_first_real_coordinate_le
    (π₀ : Representation ℂ K₀ V₀) (d₀ : L₀ →ₗ⁅ℝ⁆ Module.End ℂ V₀)
    (x : Fin (r + 1) → ℝ)
    (horder : ∀ i : Fin r, x i.succ ≤ x i.castSucc)
    (hnonneg : 0 ≤ x (Fin.last r))
    (h8 : IsUnitarizable π₀ d₀ → ∃ q : X,
      (∀ i, eRoot.equivFun q i = x i) ∧ IsUnitarizable (π q) (d q))
    (hu : IsUnitarizable π₀ d₀) :
    x 0 ≤ (r + 1 : ℕ) - (1 / 2 : ℝ) := by
  by_contra hh
  have hbad := typeB_violation_of_first_coordinate_gt x (lt_of_not_ge hh)
  exact lemma148 P eRoot heB σ e h12_5 c w₀ hw₀ Q h13_7_19 T h13_9 h13_12 π d
    h13_10 π₀ d₀ x horder hnonneg h8 hbad.symm hu

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.metaplectic_simple_coroot_le
#print axioms Langlands.RealCoveringGroups.lemma148
#print axioms Langlands.RealCoveringGroups.lemma148_first_real_coordinate_le
