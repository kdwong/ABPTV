import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFixedCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanRootNegation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveRootHighestWeight

/-!
# Actual highest weights from the compact root decomposition

Home node: unitary_shimura.compact_root_highest_weight.
The positive roots in the subtraction conclusion have nonzero original
adjoint root spaces. Both triangular sums, ordinary negative root spaces,
and actual differentiated irreducibility are derived in the proof.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

private theorem negative_rootSubalgebra_le_positive_weight_spaces
    {U : Type*} [LieRing U] [LieAlgebra ℂ U]
    (h : LieSubalgebra ℂ U) [LieRing.IsNilpotent h]
    (hroot : ∀ a : h → ℂ, rootSpace h a = weightSpace U a)
    (hneg : ∀ a : h → ℂ, rootSpace h a ≠ ⊥ → rootSpace h (-a) ≠ ⊥)
    (H₀ : h) :
    (positiveRootSubalgebra h (-H₀)).toSubmodule ≤
      ⨆ a : {a : Module.Dual ℂ h //
        rootSpace h (a : h → ℂ) ≠ ⊥ ∧ 0 < (a H₀).re},
        (weightSpace U (fun H : h ↦ -(a.1 H))).toSubmodule := by
  change (⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a (-H₀)).re),
    rootSpace h (a : h → ℂ)).toSubmodule ≤ _
  simp only [LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
  by_cases hb : rootSpace h (a : h → ℂ) = ⊥
  · simp only [hb, LieSubmodule.bot_toSubmodule, bot_le]
  · let j : {a : Module.Dual ℂ h //
        rootSpace h (a : h → ℂ) ≠ ⊥ ∧ 0 < (a H₀).re} :=
      ⟨-a, hneg a hb, by simpa only [map_neg, LinearMap.neg_apply] using ha⟩
    apply le_iSup_of_le j
    have he : (fun H : h ↦ -(j.1 H)) = (a : h → ℂ) := by
      funext H
      simp only [j, LinearMap.neg_apply, neg_neg]
    rw [he, ← hroot a]

local instance compactRootHighestWeightRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieAlgebra.IsSemisimple ℝ L]

local instance compactRootHighestWeightTangentFinite :
    FiniteDimensional ℝ (GroupLieAlgebra I K) := by
  change FiniteDimensional ℝ E
  infer_instance

/-- For the original differentiated connected representation, the actual
inverse-image fixed Cartan and a regular real evaluation give a usual
highest vector and subtraction by genuine positive compact roots.

Blueprint: unitary_shimura.compact_root_highest_weight
-/
theorem exists_highestWeight_actual_finiteRepresentation_of_fixed_cartan
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (d : GroupLieAlgebra I K →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
    (hr : LinearMap.range d.toLinearMap = (fixedLieSubalgebra θ).toSubmodule)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hcent : ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b) :
    let A := complexifiedLieSubalgebra (b.comap d)
    letI : A.IsCartanSubalgebra :=
      letI := isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
      isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
    let dρ := complexifiedFiniteRepresentationLieHom hV ρ hρ
    letI : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V dρ
    letI : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V dρ
    ∀ (H₀ : A),
      (∀ a : Module.Dual ℂ A, rootSpace A (a : A → ℂ) ≠ ⊥ →
        (a H₀).re = 0 → a = 0) →
      ∃ highest : Module.Dual ℂ A, ∃ v : V,
        IsHighestWeightVector A (positiveRootSubalgebra A H₀) highest v ∧
        ∀ ξ : Module.Dual ℂ A, weightSpace V (ξ : A → ℂ) ≠ ⊥ →
          highest - ξ ∈ AddSubmonoid.closure
            {a : Module.Dual ℂ A | rootSpace A (a : A → ℂ) ≠ ⊥ ∧ 0 < (a H₀).re} := by
  dsimp only
  let A := complexifiedLieSubalgebra (b.comap d)
  let : (b.comap d).IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
  let : A.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
  let dρ := complexifiedFiniteRepresentationLieHom hV ρ hρ
  let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V dρ
  let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V dρ
  let : Module.Finite ℂ V := hV
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) ρ.asModule
  let : LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V :=
    isIrreducible_complexifiedFiniteRepresentation hV ρ hρ
  intro H₀ hreg
  let P : Set (Module.Dual ℂ A) :=
    {a | rootSpace A (a : A → ℂ) ≠ ⊥ ∧ 0 < (a H₀).re}
  let α : P → Module.Dual ℂ A := Subtype.val
  have hfix (x : GroupLieAlgebra I K) : θ (d x) = d x := by
    have hm : d x ∈ LinearMap.range d.toLinearMap := ⟨x, rfl⟩
    rw [hr] at hm
    exact (mem_fixedLieSubalgebra θ (d x)).mp hm
  have hroot := rootSpace_complexified_comap_eq_weightSpace d hd b
  have hneg := rootSpace_neg_ne_bot_complexified_comap_of_fixed_image θ hθ d hd hfix b
  have hn := negative_rootSubalgebra_le_positive_weight_spaces A hroot hneg H₀
  obtain ⟨highest, v, hv⟩ := exists_highestWeightVector_positiveRootSubalgebra (V := V) A H₀
  refine ⟨highest, v, hv, ?_⟩
  have hrange : Set.range α = P := by
    ext a
    constructor
    · rintro ⟨j, rfl⟩
      exact j.property
    · intro ha
      exact ⟨⟨a, ha⟩, rfl⟩
  intro ξ hξ
  change highest - ξ ∈ AddSubmonoid.closure P
  rw [← hrange]
  exact IsHighestWeightVector.sub_weight_mem_closure A
    (positiveRootSubalgebra A (-H₀)) (positiveRootSubalgebra A H₀)
    (nonnegativeRootSubalgebra A H₀)
    (negative_sup_nonnegative_rootSubalgebra_eq_top A H₀)
    (nonnegative_rootSubalgebra_eq_cartan_sup_positive A H₀ hreg)
    α hn highest v hv ξ hξ

end Langlands.RealCoveringGroups
