import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Positive translates under the original compact reflection action

The original compact normalizer action has a maximum for every original
real linear functional on an orbit. The original reflection formula and
strict positivity on the original coroots imply the required signs.
Original root permutations preserve regularity along that same orbit.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Original compact maximization and original represented reflections
give an orbit point positive on every prescribed functional.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_positive_translate_of_compact_reflections
    {N V J : Type*} [Group N] [TopologicalSpace N] [CompactSpace N]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (σ : N →* (V ≃ₗ[ℝ] V)) (hσ : ∀ X : V, Continuous (fun n ↦ σ n X))
    (α : J → V →ₗ[ℝ] ℝ) (H : J → V) (q : V →ₗ[ℝ] ℝ)
    (hpos : ∀ j, 0 < q (H j))
    (hreflection : ∀ j, ∃ s : N, ∀ Y : V, σ s Y = Y - α j Y • H j)
    (X : V) (hregular : ∀ n : N, ∀ j, α j (σ n X) ≠ 0) :
    ∃ u : N, ∀ j, 0 < α j (σ u X) := by
  let F (n : N) := q (σ n X)
  have hF : Continuous F := q.toContinuousLinearMap.continuous.comp (hσ X)
  obtain ⟨u, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set N).Nonempty from ⟨1, Set.mem_univ _⟩) hF.continuousOn
  refine ⟨u, ?_⟩
  intro j
  obtain ⟨s, hs⟩ := hreflection j
  have hbound := hmax (Set.mem_univ (s * u))
  change F (s * u) ≤ F u at hbound
  have hvalue : F (s * u) = F u - α j (σ u X) * q (H j) := by
    change q (σ (s * u) X) = q (σ u X) - α j (σ u X) * q (H j)
    rw [map_mul]
    change q (σ s (σ u X)) = _
    rw [hs, map_sub, map_smul]
    rfl
  rw [hvalue] at hbound
  have hmul : 0 ≤ α j (σ u X) * q (H j) := by linarith
  have hnonneg : 0 ≤ α j (σ u X) :=
    (mul_nonneg_iff_of_pos_right (hpos j)).mp hmul
  exact lt_of_le_of_ne hnonneg (hregular u j).symm

set_option backward.isDefEq.respectTransparency false in
/-- Original root permutation identities derive the regularity needed
for the original compact reflection argument on a selected root set.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_positive_translate_of_compact_root_permutations
    {N V Φ : Type*} [Group N] [TopologicalSpace N] [CompactSpace N]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (σ : N →* (V ≃ₗ[ℝ] V)) (hσ : ∀ X : V, Continuous (fun n ↦ σ n X))
    (α : Φ → V →ₗ[ℝ] ℝ) (H : Φ → V) (q : V →ₗ[ℝ] ℝ)
    (positive : Finset Φ)
    (hpos : ∀ i ∈ positive, 0 < q (H i))
    (hreflection : ∀ i ∈ positive, ∃ s : N, ∀ Y : V, σ s Y = Y - α i Y • H i)
    (π : N → Equiv.Perm Φ)
    (hπ : ∀ n i Y, α i (σ n Y) = α (π n i) Y)
    (X : V) (hregular : ∀ i, α i X ≠ 0) :
    ∃ u : N, ∀ i ∈ positive, 0 < α i (σ u X) := by
  obtain ⟨u, hu⟩ := exists_positive_translate_of_compact_reflections
    σ hσ (fun i : {i // i ∈ positive} ↦ α i.1)
      (fun i : {i // i ∈ positive} ↦ H i.1) q
      (fun i ↦ hpos i.1 i.2) (fun i ↦ hreflection i.1 i.2) X (by
        intro n i
        rw [hπ]
        exact hregular _)
  exact ⟨u, fun i hi ↦ hu ⟨i, hi⟩⟩

end Langlands.RealCoveringGroups
