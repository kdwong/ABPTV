import LanglandsLean.RepresentationTheory.RealCoveringGroups.HalfModularCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The half-modular character under a double covering

Home entry: §8, the normalized inducing action from a Levi subgroup.
-/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.RealCoveringGroups

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]

/-- A continuous proper surjective group homomorphism pulls back the
Haar modular character.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem modularCharacter_apply_of_proper_surjective
    (p : E →* G) (hp : IsProperMap (p : E → G)) (hs : Function.Surjective p) (x : E) :
    Measure.modularCharacter (p x) = Measure.modularCharacter x := by
  borelize E G
  let μ : Measure E := Measure.haar
  let ν : Measure G := Measure.map p μ
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_map μ p hp.continuous hs
    (isProperMap_iff_tendsto_cocompact.mp hp).2
  have hcomp : (fun y : E ↦ p y * p x) = p ∘ (· * x) := by
    funext y
    exact (map_mul p y x).symm
  have hmap : Measure.map (· * p x) ν = Measure.modularCharacterFun x • ν := by
    calc
      Measure.map (· * p x) ν = Measure.map p (Measure.map (· * x) μ) := by
        change Measure.map (· * p x) (Measure.map p μ) = _
        rw [Measure.map_map (measurable_mul_const _) hp.continuous.measurable,
          Measure.map_map hp.continuous.measurable (measurable_mul_const _)]
        exact congrArg (fun f : E → G ↦ Measure.map f μ) hcomp
      _ = Measure.modularCharacterFun x • ν := by
        rw [Measure.map_right_mul_eq_modularCharacterFun_smul, Measure.map_smul]
  change Measure.modularCharacterFun (p x) = Measure.modularCharacterFun x
  rw [Measure.modularCharacterFun_eq_haarScalarFactor ν]
  have hFactor (ζ : Measure G) [IsFiniteMeasureOnCompacts ζ] [ζ.IsMulLeftInvariant]
      (hζ : ζ = Measure.modularCharacterFun x • ν) :
      Measure.haarScalarFactor ζ ν = Measure.modularCharacterFun x := by
    subst ζ
    simp [smul_eq_mul]
  exact hFactor _ hmap

/-- The actual half-modular character on a double covering group is the
pullback of the one downstairs.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem halfModularCharacter_comp_doubleCover
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (hC : IsCoveringMap (C.proj : E → G)) :
    (halfModularCharacter : G →* ℂˣ).comp C.proj = (halfModularCharacter : E →* ℂˣ) := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  change ((halfModularCharacter (C.proj x) : ℂˣ) : ℂ) = ((halfModularCharacter x : ℂˣ) : ℂ)
  simp only [halfModularCharacter_coe,
    modularCharacter_apply_of_proper_surjective C.proj (proj_isProperMap C hC) C.surjective x]

end Langlands.RealCoveringGroups
