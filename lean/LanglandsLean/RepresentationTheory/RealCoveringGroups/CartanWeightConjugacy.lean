import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedFiniteRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationAdjoint
import Mathlib.Algebra.Lie.Weights.Basic

/-!
# Actual Cartan weight spaces under normalizer conjugation

Home node: unitary_shimura.cartan_weight_conjugacy.
The normalizer acts by the restriction of the actual complexified adjoint
Lie equivalence, and the underlying representation on the original space
transports ordinary weight spaces and their evaluations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieModule
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance cartanWeightConjugacyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The original representation transports an ordinary Cartan weight space
to its weight space composed with inverse restricted adjoint conjugation.

Blueprint: unitary_shimura.cartan_weight_conjugacy
-/
theorem weightSpace_map_complexified_lieAdjoint
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) (g : K)
    (hg : a.map (complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) g)).toLieHom = a) :
    let e := (complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) g)).ofSubalgebras a a hg
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
    letI : LieRingModule a V := LieRingModule.compLieHom V d
    letI : LieModule ℂ a V := LieModule.compLieHom V d
    ∀ ξ : Module.Dual ℂ a,
      (weightSpace V (ξ : a → ℂ)).toSubmodule.map (ρ g) =
        (weightSpace V ((ξ.comp e.symm.toLinearMap) : a → ℂ)).toSubmodule := by
  dsimp only
  let e := (complexificationLieEquiv
    (LieGroups.lieAdjointEquiv (I := I) g)).ofSubalgebras a a hg
  let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
  let : LieRingModule a V := LieRingModule.compLieHom V d
  let : LieModule ℂ a V := LieModule.compLieHom V d
  have hact (X : a) (v : V) : ⁅e X, ρ g v⁆ = ρ g ⁅X, v⁆ := by
    change complexifiedFiniteRepresentationDifferential hV ρ hρ (e X : _) (ρ g v) =
      ρ g (complexifiedFiniteRepresentationDifferential hV ρ hρ (X : _) v)
    rw [LieEquiv.ofSubalgebras_apply]
    exact complexifiedFiniteRepresentationDifferential_lieAdjoint hV ρ hρ g X v
  intro ξ
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    apply (mem_weightSpace _ _).mpr
    intro X
    have hh := hact (e.symm X) v
    have hv' := (mem_weightSpace _ _).mp hv (e.symm X)
    rw [e.apply_symm_apply, hv', map_smul] at hh
    exact hh
  · intro w hw
    refine ⟨ρ g⁻¹ w, ?_, ρ.self_inv_apply g w⟩
    apply (mem_weightSpace _ _).mpr
    intro X
    apply (ρ.apply_bijective g).1
    have hh := hact X (ρ g⁻¹ w)
    rw [ρ.self_inv_apply] at hh
    have hw' := (mem_weightSpace _ _).mp hw (e X)
    change ⁅e X, w⁆ = ξ (e.symm (e X)) • w at hw'
    rw [e.symm_apply_apply] at hw'
    rw [hw'] at hh
    rw [map_smul, ρ.self_inv_apply]
    exact hh.symm

/-- Nonzero ordinary weight spaces are preserved by the actual normalizer
action on the Cartan dual.

Blueprint: unitary_shimura.cartan_weight_conjugacy
-/
theorem weightSpace_ne_bot_comp_normalizer_iff
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) (g : K)
    (hg : a.map (complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) g)).toLieHom = a) :
    let e := (complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) g)).ofSubalgebras a a hg
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
    letI : LieRingModule a V := LieRingModule.compLieHom V d
    letI : LieModule ℂ a V := LieModule.compLieHom V d
    ∀ ξ : Module.Dual ℂ a,
      weightSpace V ((ξ.comp e.symm.toLinearMap) : a → ℂ) ≠ ⊥ ↔
        weightSpace V (ξ : a → ℂ) ≠ ⊥ := by
  dsimp only
  let e := (complexificationLieEquiv
    (LieGroups.lieAdjointEquiv (I := I) g)).ofSubalgebras a a hg
  let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
  let : LieRingModule a V := LieRingModule.compLieHom V d
  let : LieModule ℂ a V := LieModule.compLieHom V d
  intro ξ
  have hm := weightSpace_map_complexified_lieAdjoint hV ρ hρ a g hg ξ
  have hf : (weightSpace V (ξ : a → ℂ)).toSubmodule.map (ρ g) = ⊥ ↔
      (weightSpace V (ξ : a → ℂ)).toSubmodule = ⊥ := by
    constructor
    · intro hb
      apply Submodule.map_injective_of_injective (ρ.apply_bijective g).1
      simpa only [Submodule.map_bot] using hb
    · intro hb
      rw [hb, Submodule.map_bot]
  rw [hm] at hf
  simpa only [LieSubmodule.toSubmodule_eq_bot] using not_congr hf

/-- A Cartan weight evaluation equals an evaluation at the actual
normalizer translate by another weight of the same original representation.

Blueprint: unitary_shimura.cartan_weight_conjugacy
-/
theorem exists_weight_evaluation_eq_of_lieAdjoint
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) (g : K)
    (hg : a.map (complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) g)).toLieHom = a) :
    let e := (complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) g)).ofSubalgebras a a hg
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
    letI : LieRingModule a V := LieRingModule.compLieHom V d
    letI : LieModule ℂ a V := LieModule.compLieHom V d
    ∀ ξ : Module.Dual ℂ a, weightSpace V (ξ : a → ℂ) ≠ ⊥ → ∀ X : a,
      ∃ ν : Module.Dual ℂ a, weightSpace V (ν : a → ℂ) ≠ ⊥ ∧ ξ X = ν (e X) := by
  dsimp only
  let e := (complexificationLieEquiv
    (LieGroups.lieAdjointEquiv (I := I) g)).ofSubalgebras a a hg
  let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
  let : LieRingModule a V := LieRingModule.compLieHom V d
  let : LieModule ℂ a V := LieModule.compLieHom V d
  intro ξ hξ X
  refine ⟨ξ.comp e.symm.toLinearMap,
    (weightSpace_ne_bot_comp_normalizer_iff hV ρ hρ a g hg ξ).mpr hξ, ?_⟩
  change ξ X = ξ (e.symm (e X))
  rw [e.symm_apply_apply]

end Langlands.RealCoveringGroups
