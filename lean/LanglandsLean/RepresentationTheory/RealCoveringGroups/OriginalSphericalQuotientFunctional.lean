import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactInvariantFunctional
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations

/-!
# The normalized functional on the actual original spherical quotient

The original inclusion and quotient intertwiners give smooth local
finiteness and the one-dimensional fixed space on that same original
quotient. Its original nonzero trivial-type map prescribes the vector
on which the unique compact-invariant functional is normalized.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H K g V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [ChartedSpace H K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]

local instance originalQuotientFunctionalRealModule (Z : Type*)
    [AddCommGroup Z] [Module ℂ Z] : Module ℝ Z := Module.restrictScalars ℝ ℂ Z
local instance originalQuotientFunctionalRealTower (Z : Type*)
    [AddCommGroup Z] [Module ℂ Z] : IsScalarTower ℝ ℂ Z :=
  IsScalarTower.restrictScalars ℝ ℂ Z

variable (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

local instance originalQuotientFunctionalSubmoduleAddCommGroup
    (P : Submodule (jointActionAlgebra ρ σ) V) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ σ) P

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Every actual original spherical quotient has its unique original
compact-invariant functional normalized on the image of one under its
original nonzero trivial-type intertwiner. The quotient's smoothness
and fixed-space dimension are derived from the original ambient action.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem existsUnique_normalized_functional_original_spherical_subquotient
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hdim : Module.finrank ℂ ρ.invariants = 1)
    (P : Submodule (jointActionAlgebra ρ σ) V)
    (N : Submodule (jointActionAlgebra ρ σ) P)
    (f : (Representation.trivial ℂ K ℂ).IntertwiningMap
      (algebraActionRepresentation (jointActionCompactHom ρ σ) (P ⧸ N))) (hf : f ≠ 0) :
    ∃! l : (P ⧸ N) →ₗ[ℂ] ℂ, l (f 1) = 1 ∧
      ∀ (k : K) (x : P ⧸ N),
        l (algebraActionRepresentation (jointActionCompactHom ρ σ) (P ⧸ N) k x) = l x := by
  let κ := jointActionCompactHom ρ σ
  let rV := algebraActionRepresentation κ V
  let rP := algebraActionRepresentation κ P
  let rQ := algebraActionRepresentation κ (P ⧸ N)
  have hV : IsSmoothLocallyFinite (I := I) rV := by
    change IsSmoothLocallyFinite (I := I)
      (algebraActionRepresentation (jointActionCompactHom ρ σ) V)
    rw [algebraActionRepresentation_jointActionCompactHom]
    exact hρ
  have hdimV : Module.finrank ℂ rV.invariants = 1 := by
    change Module.finrank ℂ
      (algebraActionRepresentation (jointActionCompactHom ρ σ) V).invariants = 1
    rw [algebraActionRepresentation_jointActionCompactHom]
    exact hdim
  let j : rP.IntertwiningMap rV := algebraActionIntertwiner κ P.subtype
  let q : rP.IntertwiningMap rQ := algebraActionIntertwiner κ N.mkQ
  have hj : Function.Injective j := Subtype.val_injective
  have hq : Function.Surjective q := N.mkQ_surjective
  have hQ : IsSmoothLocallyFinite (I := I) rQ := (hV.of_injective j hj).of_surjective q hq
  have hf₁ : f 1 ≠ 0 := by
    intro hz
    apply hf
    apply DFunLike.ext
    intro c
    change f c = 0
    have hfc : f c = c • f 1 := by
      change f.toLinearMap c = c • f.toLinearMap 1
      simpa only [smul_eq_mul, mul_one] using f.map_smul c (1 : ℂ)
    rw [hfc, hz, smul_zero]
  let w : rQ.invariants := ⟨f 1, fun k ↦ by
    simpa only [Representation.trivial_apply, Module.End.one_apply] using
      (f.isIntertwining (Representation.trivial ℂ K ℂ) rQ k (1 : ℂ)).symm⟩
  have hw : w ≠ 0 := by
    intro hz
    exact hf₁ (congrArg Subtype.val hz)
  have hdimQ : Module.finrank ℂ rQ.invariants = 1 :=
    finrank_invariants_eq_one_of_subquotient hV j hj q hq hdimV w hw
  exact existsUnique_normalized_compactInvariant_functional rQ hQ hdimQ w hw

end Langlands.RealCoveringGroups
