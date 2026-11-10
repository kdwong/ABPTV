import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanNormalizerAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLevel

/-!
# Highest-weight bounds from the actual normalizer reflections

Home node: unitary_shimura.normalizer_highest_weight_bounds.
The actual normalizer action supplies dominant directions and preserved
ordinary weight evaluations. Positive-root subtraction and real values
on the tested directions give the highest-weight norm criterion.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieModule
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

private theorem complex_weight_norm_le_iff_highest_real_le
    {W J : Type*} [AddCommGroup W] [Module ℂ W]
    (weights : Set (Module.Dual ℂ W)) (highest : Module.Dual ℂ W)
    (hhighest : highest ∈ weights) (α : J → Module.Dual ℂ W)
    (hweights : ∀ ξ ∈ weights, highest - ξ ∈ AddSubmonoid.closure (Set.range α))
    (D : Set W) (hneg : ∀ X ∈ D, -X ∈ D)
    (hreal : ∀ X ∈ D, ∀ ξ ∈ weights, (ξ X).im = 0)
    (hdominant : ∀ X ∈ D, ∃ Y ∈ D, (∀ j, 0 ≤ (α j Y).re) ∧
      ∀ ξ ∈ weights, ∃ ν ∈ weights, ξ X = ν Y) (k : ℝ) :
    (∀ X ∈ D, ∀ ξ ∈ weights, ‖ξ X‖ ≤ k) ↔ ∀ X ∈ D, (highest X).re ≤ k := by
  constructor
  · intro h X hX
    exact (Complex.re_le_norm _).trans (h X hX highest hhighest)
  · intro h
    have upper (X : W) (hX : X ∈ D) (ξ : Module.Dual ℂ W) (hξ : ξ ∈ weights) :
        (ξ X).re ≤ k := by
      obtain ⟨Y, hY, hdom, hmove⟩ := hdominant X hX
      obtain ⟨ν, hν, heval⟩ := hmove ξ hξ
      let C : AddSubmonoid (Module.Dual ℂ W) :=
        { carrier := {χ | 0 ≤ (χ Y).re}
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb ↦ by
            change 0 ≤ (a Y).re at ha
            change 0 ≤ (b Y).re at hb
            change 0 ≤ ((a + b) Y).re
            simpa only [LinearMap.add_apply, Complex.add_re] using add_nonneg ha hb }
      have hclosure : AddSubmonoid.closure (Set.range α) ≤ C :=
        AddSubmonoid.closure_le.mpr (by rintro _ ⟨j, rfl⟩; exact hdom j)
      have hd := hclosure (hweights ν hν)
      change 0 ≤ ((highest - ν) Y).re at hd
      simp only [LinearMap.sub_apply, Complex.sub_re] at hd
      rw [heval]
      linarith [h Y hY]
    intro X hX ξ hξ
    have he : ξ X = ((ξ X).re : ℂ) := Complex.ext rfl (hreal X hX ξ hξ)
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, upper X hX ξ hξ⟩
    have hl := upper (-X) (hneg X hX) ξ hξ
    rw [map_neg, Complex.neg_re] at hl
    linarith

attribute [local instance] LieRing.ofAssociativeRing

local instance normalizerHighestWeightRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- Actual normalizer reflections and ordinary highest-weight subtraction
give the highest-weight inequalities for the actual Cartan weight bounds.

Blueprint: unitary_shimura.normalizer_highest_weight_bounds
-/
theorem weight_norm_le_iff_highestWeight_le_of_normalizer_reflections
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) (N : Subgroup K)
    (hN : ∀ g : N, a.map (complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) (g : K))).toLieHom = a)
    (D : Set a) (hfinite : D.Finite) (hneg : ∀ X ∈ D, -X ∈ D)
    (hstable : ∀ g : N, ∀ X ∈ D, cartanNormalizerAdjointHom a N hN g X ∈ D)
    (α : J → Module.Dual ℂ a) (r : J → a) (q : Module.Dual ℝ a)
    (hpos : ∀ j, 0 < q (r j))
    (hreflect : ∀ j, ∃ s : N, ∀ X ∈ D,
      cartanNormalizerAdjointHom a N hN s X = X - (α j X).re • r j) :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
    letI : LieRingModule a V := LieRingModule.compLieHom V d
    letI : LieModule ℂ a V := LieModule.compLieHom V d
    ∀ highest : Module.Dual ℂ a, weightSpace V (highest : a → ℂ) ≠ ⊥ →
      (∀ ξ : Module.Dual ℂ a, weightSpace V (ξ : a → ℂ) ≠ ⊥ →
        highest - ξ ∈ AddSubmonoid.closure (Set.range α)) →
      (∀ X ∈ D, ∀ ξ : Module.Dual ℂ a, weightSpace V (ξ : a → ℂ) ≠ ⊥ →
        (ξ X).im = 0) → ∀ k : ℝ,
      (∀ X ∈ D, ∀ ξ : Module.Dual ℂ a,
        weightSpace V (ξ : a → ℂ) ≠ ⊥ → ‖ξ X‖ ≤ k) ↔
        ∀ X ∈ D, (highest X).re ≤ k := by
  dsimp only
  let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
  let : LieRingModule a V := LieRingModule.compLieHom V d
  let : LieModule ℂ a V := LieModule.compLieHom V d
  intro highest hhighest hweights hreal k
  let αr : J → Module.Dual ℝ a :=
    fun j ↦ Complex.reLm.comp ((α j).restrictScalars ℝ)
  have hdom := exists_dominant_direction_preserving_weight_evaluations hV ρ hρ a N hN
    D hfinite hstable αr r q hpos hreflect
  exact complex_weight_norm_le_iff_highest_real_le
    {ξ : Module.Dual ℂ a | weightSpace V (ξ : a → ℂ) ≠ ⊥}
    highest hhighest α hweights D hneg hreal hdom k

end Langlands.RealCoveringGroups
