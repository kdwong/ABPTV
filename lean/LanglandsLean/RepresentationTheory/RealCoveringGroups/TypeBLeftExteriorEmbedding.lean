import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLeftFactorDescent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCayleyReferencePlane

/-! Exterior-power realizations of the left factor in Lemma 12.10. -/

noncomputable section

open Matrix RealCoveringGroup Representation
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {L V : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "J" => Fin (n + 1)
local notation "P" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2700000 in
/-- Triviality of the left scalar and a unit bound on the reference plane
give an embedding in an ordinary exterior power. With bound zero the
left representation itself is trivial. -/
theorem exists_typeBLeftFactor_exteriorEmbedding
    (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
    (hp : IsCoveringMap (C.proj : L → SO))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V) [IsIrreducible ρ]
    (hz : ρ C.z = 1) (e : P) (b : ℤ) (hb : b ≤ 1) :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
    letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₒ) hV ρ),
      HasRepresentationLevelAtMost hV ρ hρ
        (fun _ : Unit ↦ rootCompactGenerator (I := Iₒ) (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (b : ℝ) →
      ∃ (σ : Representation ℂ SO V), IsIrreducible σ ∧ σ.comp C.proj = ρ ∧
        ∃ k ≤ (n + 1) / 2,
          ∃ F : σ.IntertwiningMap (compactExteriorPowerRepresentation (ι := J) k),
            Function.Injective F ∧ (b = 0 → k = 0 ∧ ρ = 1) := by
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
  letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
  intro hρ hbound
  obtain ⟨σ, hσ, hσi, he, hlevel⟩ := exists_typeBLeftFactor_descend C hp hV ρ hz hρ
  letI := hσi
  have hbound' := (hlevel (fun _ : Unit ↦ e) (b : ℝ)).mp hbound
  obtain ⟨k, hk, f, hf, hzero⟩ :=
    exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_reference_bound
      e hV σ hσ b hb (hbound'.2 ())
  refine ⟨σ, hσi, he, k, by simpa only [Fintype.card_fin] using hk, f, hf, fun h ↦ ?_⟩
  obtain ⟨hk₀, htriv⟩ := hzero h
  exact ⟨hk₀, by rw [← he, htriv]; rfl⟩

end Langlands.RealCoveringGroups

