import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanWeightConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteOrbitDominance

/-!
# The actual Cartan normalizer action and dominant evaluations

Home node: unitary_shimura.cartan_normalizer_action.
The action is the restriction of the original complexified adjoint action.
Finite-orbit dominance and actual weight-space transport supply the
dominant direction and its preserved weight evaluations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieModule
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance cartanNormalizerActionRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

omit [I.Boundaryless] [T2Space K] in
/-- The identity acts identically under the complexified adjoint action. -/
theorem complexifiedAdjoint_one (z : ℂ ⊗[ℝ] GroupLieAlgebra I K) :
    complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (1 : K)) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c X =>
    simp only [complexificationLieEquiv_tmul, LieGroups.lieAdjointEquiv_apply,
      LieGroups.lieAdjoint_one, ContinuousLinearMap.id_apply]
  | add z w hz hw => simp only [map_add, hz, hw]

omit [I.Boundaryless] [T2Space K] in
/-- Multiplication acts by composition under the complexified adjoint action. -/
theorem complexifiedAdjoint_mul (g h : K)
    (z : ℂ ⊗[ℝ] GroupLieAlgebra I K) :
    complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (g * h)) z =
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
        (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) h) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c X =>
    simp only [complexificationLieEquiv_tmul, LieGroups.lieAdjointEquiv_apply,
      LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
  | add z w hz hw => simp only [map_add, hz, hw]

omit [I.Boundaryless] [T2Space K] in
/-- The adjoint representation of a subgroup preserving a complex Cartan
is the restriction of the original complexified adjoint action.

Blueprint: unitary_shimura.cartan_normalizer_action
-/
def cartanNormalizerAdjointHom
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) (N : Subgroup K)
    (hN : ∀ g : N, a.map (complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) (g : K))).toLieHom = a) :
    N →* (a ≃ₗ[ℂ] a) where
  toFun g := ((complexificationLieEquiv
    (LieGroups.lieAdjointEquiv (I := I) (g : K))).ofSubalgebras a a (hN g)).toLinearEquiv
  map_one' := by
    ext X
    exact complexifiedAdjoint_one (X : ℂ ⊗[ℝ] GroupLieAlgebra I K)
  map_mul' g h := by
    ext X
    exact complexifiedAdjoint_mul (g : K) (h : K) (X : ℂ ⊗[ℝ] GroupLieAlgebra I K)

omit [I.Boundaryless] [T2Space K] in
/-- Represented reflections in the actual Cartan normalizer and finiteness
of the invariant directions give a dominant normalizer translate.

Blueprint: unitary_shimura.cartan_normalizer_action
-/
theorem exists_normalizer_nonnegative_of_finite_invariant_set
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) (N : Subgroup K)
    (hN : ∀ g : N, a.map (complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) (g : K))).toLieHom = a)
    (D : Set a) (hfinite : D.Finite)
    (hstable : ∀ g : N, ∀ X ∈ D, cartanNormalizerAdjointHom a N hN g X ∈ D)
    (α : J → Module.Dual ℝ a) (r : J → a) (q : Module.Dual ℝ a)
    (hpos : ∀ j, 0 < q (r j))
    (hreflect : ∀ j, ∃ s : N, ∀ X ∈ D,
      cartanNormalizerAdjointHom a N hN s X = X - α j X • r j)
    (X : a) (hX : X ∈ D) :
    ∃ g : N, ∀ j, 0 ≤ α j (cartanNormalizerAdjointHom a N hN g X) := by
  let : MulAction N a := MulAction.compHom a (cartanNormalizerAdjointHom a N hN)
  exact exists_smul_nonnegative_of_finite_invariant_set D hfinite hstable α r q hpos
    hreflect X hX

/-- The dominant representative obtained from actual normalizer reflections
preserves every ordinary Cartan weight evaluation of the original representation.

Blueprint: unitary_shimura.cartan_normalizer_action
-/
theorem exists_dominant_direction_preserving_weight_evaluations
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) (N : Subgroup K)
    (hN : ∀ g : N, a.map (complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) (g : K))).toLieHom = a)
    (D : Set a) (hfinite : D.Finite)
    (hstable : ∀ g : N, ∀ X ∈ D, cartanNormalizerAdjointHom a N hN g X ∈ D)
    (α : J → Module.Dual ℝ a) (r : J → a) (q : Module.Dual ℝ a)
    (hpos : ∀ j, 0 < q (r j))
    (hreflect : ∀ j, ∃ s : N, ∀ X ∈ D,
      cartanNormalizerAdjointHom a N hN s X = X - α j X • r j) :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
    letI : LieRingModule a V := LieRingModule.compLieHom V d
    letI : LieModule ℂ a V := LieModule.compLieHom V d
    ∀ X ∈ D, ∃ Y ∈ D, (∀ j, 0 ≤ α j Y) ∧
      ∀ ξ : Module.Dual ℂ a, weightSpace V (ξ : a → ℂ) ≠ ⊥ →
        ∃ ν : Module.Dual ℂ a, weightSpace V (ν : a → ℂ) ≠ ⊥ ∧ ξ X = ν Y := by
  dsimp only
  let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
  let : LieRingModule a V := LieRingModule.compLieHom V d
  let : LieModule ℂ a V := LieModule.compLieHom V d
  intro X hX
  obtain ⟨g, hg⟩ := exists_normalizer_nonnegative_of_finite_invariant_set a N hN D
    hfinite hstable α r q hpos hreflect X hX
  refine ⟨cartanNormalizerAdjointHom a N hN g X, hstable g X hX, hg, ?_⟩
  intro ξ hξ
  exact exists_weight_evaluation_eq_of_lieAdjoint hV ρ hρ a (g : K) (hN g) ξ hξ X

end Langlands.RealCoveringGroups
