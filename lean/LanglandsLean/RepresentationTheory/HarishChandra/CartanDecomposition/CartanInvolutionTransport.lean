import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedCartanRadical
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.FullCentreLieEquivalence

/-!
# The original full and derived Cartan involutions under a Lie equivalence

The given original equivalence restricts to the original derived ideals.
The original Killing forms and their twisted positive forms are compared
through this same restriction. The full centre is transported in full.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed original Lie equivalence restricts to the original
derived ideals, with its original pointwise formula.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_derivedSeries_lieEquiv_of_lieEquiv
    {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    (e : L ≃ₗ⁅ℝ⁆ M) (n : ℕ) :
    ∃ d : derivedSeries ℝ L n ≃ₗ⁅ℝ⁆ derivedSeries ℝ M n,
      ∀ X : derivedSeries ℝ L n, (d X : M) = e (X : L) := by
  have hforward (X : L) (hX : X ∈ derivedSeries ℝ L n) :
      e X ∈ derivedSeries ℝ M n :=
    (LieIdeal.derivedSeries_map_le (f := e.toLieHom) n) (LieIdeal.mem_map hX)
  have hbackward (Y : M) (hY : Y ∈ derivedSeries ℝ M n) :
      e.symm Y ∈ derivedSeries ℝ L n :=
    (LieIdeal.derivedSeries_map_le (f := e.symm.toLieHom) n) (LieIdeal.mem_map hY)
  let d : derivedSeries ℝ L n ≃ₗ⁅ℝ⁆ derivedSeries ℝ M n := {
    toFun := fun X ↦ ⟨e (X : L), hforward _ X.property⟩
    invFun := fun Y ↦ ⟨e.symm (Y : M), hbackward _ Y.property⟩
    left_inv := fun X ↦ Subtype.ext (e.symm_apply_apply (X : L))
    right_inv := fun Y ↦ Subtype.ext (e.apply_symm_apply (Y : M))
    map_add' := fun X Y ↦ Subtype.ext (e.map_add (X : L) (Y : L))
    map_smul' := fun t X ↦ Subtype.ext (e.map_smul t (X : L))
    map_lie' := by
      intro X Y
      exact Subtype.ext (e.map_lie (X : L) (Y : L)) }
  exact ⟨d, fun _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Intertwining of the original involutions identifies the original
twisted Killing forms and transports their positive definiteness.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem cartanForm_posDef_of_lieEquiv_intertwining
    {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    (e : L ≃ₗ⁅ℝ⁆ M) (θ : L ≃ₗ⁅ℝ⁆ L) (η : M ≃ₗ⁅ℝ⁆ M)
    (he : ∀ X, e (θ X) = η (e X))
    (hpos : (cartanForm θ).toQuadraticMap.PosDef) :
    (cartanForm η).toQuadraticMap.PosDef := by
  have hform (X : L) : cartanForm η (e X) (e X) = cartanForm θ X X := by
    change -killingForm ℝ M (e X) (η (e X)) = -killingForm ℝ L X (θ X)
    rw [← he X]
    exact congrArg Neg.neg (LieAlgebra.killingForm_of_equiv_apply e X (θ X))
  intro Y hY
  have hne : e.symm Y ≠ 0 := by
    intro hz
    apply hY
    have hh := congrArg e hz
    simpa only [e.apply_symm_apply, map_zero] using hh
  have hp := hpos (e.symm Y) hne
  change 0 < cartanForm θ (e.symm Y) (e.symm Y) at hp
  change 0 < cartanForm η Y Y
  have hh := hform (e.symm Y)
  rw [e.apply_symm_apply] at hh
  rw [hh]
  exact hp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Conjugation through the prescribed original Lie equivalence retains
involutivity, positivity of the actual derived Cartan form, and negation
of the complete original centre.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem derivedCartanProperties_transport
    {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    (e : L ≃ₗ⁅ℝ⁆ M) (θ : L ≃ₗ⁅ℝ⁆ L) (hinv : Function.Involutive θ)
    (hpos : (cartanForm (derivedLieEquiv θ)).toQuadraticMap.PosDef)
    (hZ : ∀ Z ∈ center ℝ L, θ Z = -Z) :
    let η := e.symm.trans (θ.trans e)
    Function.Involutive η ∧ Function.Involutive (derivedLieEquiv η) ∧
      (cartanForm (derivedLieEquiv η)).toQuadraticMap.PosDef ∧
      ∀ Z ∈ center ℝ M, η Z = -Z := by
  let η := e.symm.trans (θ.trans e)
  have he (X : L) : e (θ X) = η (e X) := by
    simp only [η, LieEquiv.trans_apply, e.symm_apply_apply]
  have hiη : Function.Involutive η := by
    intro Y
    change e (θ (e.symm (e (θ (e.symm Y))))) = Y
    rw [e.symm_apply_apply, hinv, e.apply_symm_apply]
  obtain ⟨d, hd⟩ := exists_derivedSeries_lieEquiv_of_lieEquiv e 1
  have hintertwine (X : derivedSeries ℝ L 1) :
      d (derivedLieEquiv θ X) = derivedLieEquiv η (d X) := by
    apply Subtype.ext
    change (d (derivedLieEquiv θ X) : M) = η (d X : M)
    rw [hd, hd]
    exact he (X : L)
  have hpη := cartanForm_posDef_of_lieEquiv_intertwining d
    (derivedLieEquiv θ) (derivedLieEquiv η) hintertwine hpos
  refine ⟨hiη, derivedLieEquiv_involutive η hiη, hpη, ?_⟩
  intro Z hZ'
  have hz := mem_center_of_surjective_lieHom e.symm.toLieHom e.symm.surjective Z hZ'
  have hneg : θ (e.symm Z) = -(e.symm Z) := hZ _ hz
  change e (θ (e.symm Z)) = -Z
  rw [hneg, map_neg, e.apply_symm_apply]

end Langlands.RealCoveringGroups
