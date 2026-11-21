import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLeftExteriorEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLeftExteriorConstituents

/-! The left compact rows of Lemma 12.10. -/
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
set_option maxHeartbeats 2800000 in
/-- The irreducible left factor is the pullback of an exterior type,
with exactly the two possible Hodge constituents in middle degree. -/
theorem exists_typeBLeftFactor_row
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
      ∃ k : ℕ, (b = 0 → k = 0 ∧ ρ = 1) ∧
        ((2*k < Fintype.card J ∧
          Nonempty (ρ.Equiv ((compactExteriorPowerRepresentation (ι := J) k).comp C.proj))) ∨
        ∃ (hk : 2*k = Fintype.card J) (u : ℂ), u*u = (-1 : ℂ)^k ∧
          Nonempty (ρ.Equiv (((compactMiddleExteriorEigenspace («J» := J) k hk u).toRepresentation).comp
            C.proj))) := by
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
  letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
  intro hρ hlevel
  obtain ⟨σ, hi, he, k, hk, f, hf, hzero⟩ :=
    exists_typeBLeftFactor_exteriorEmbedding C hp hV ρ hz e b hb hρ hlevel
  letI := hi
  have hktwo : 2*k ≤ Fintype.card J := by rw [Fintype.card_fin]; omega
  refine ⟨k, hzero, ?_⟩
  subst ρ
  have pullback {Y : Type} [AddCommMonoid Y] [Module ℂ Y] {τ : Representation ℂ SO Y}
      (d : σ.Equiv τ) : Representation.Equiv (σ.comp C.proj) (τ.comp C.proj) :=
    Representation.Equiv.mk d.toLinearEquiv
      (fun g ↦ d.toIntertwiningMap.isIntertwining' (C.proj g))
  rcases orthogonalExteriorEmbedding_eq_row k hktwo σ f hf with ⟨hn, ⟨d⟩⟩ | ⟨hn, u, hu, ⟨d⟩⟩
  · exact Or.inl ⟨hn, ⟨pullback d⟩⟩
  · exact Or.inr ⟨hn, u, hu, ⟨pullback
      (τ := (compactMiddleExteriorEigenspace («J» := J) k hn u).toRepresentation) d⟩⟩

end Langlands.RealCoveringGroups

