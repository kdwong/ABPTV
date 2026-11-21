import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSplitCartanRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalReferenceIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieIdealExponentialSubgroups

/-! # The actual split Cartan of the orthogonal reference group -/

noncomputable section

open LieGroups Matrix LieAlgebra.Orthogonal
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {T J E G : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [T2Space G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "M" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "I" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra I G
local notation "B" => indefiniteDiagonal T J ℝ
local notation "SO" X:arg => (Matrix.specialOrthogonalGroup X ℝ : Type _)

local instance (priority := 2000) orthogonalReferenceCartanMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- In the faithful signature realization, the exponential Cartan
centralizer is the inverse image of the paired Cartan matrices.
All paired upper-right directions occur, and the compact intersection
is finite.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem orthogonalReferenceCartan_preimage_and_finite
    (e : J ↪ T) [Subsingleton {i : T // i ∉ Set.range e}]
    (f : G →* Mˣ) (hf : ContMDiff I 𝓘(ℝ, M) ∞ f) (hfi : Function.Injective f)
    (hform : ∀ g, (f g : M)ᵀ * B * (f g : M) = B)
    (hdet : ∀ g, (f g : M).det = 1)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hd : ∀ v, (d v : M) = matrixGroupLieDifferential f hf v)
    (a : LieSubalgebra ℝ 𝔤) (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ H : a, (d (H : 𝔤) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e (x H))
        (orthogonalProductSplitDiagonal e (x H))ᵀ 0)
    (K : Subgroup G) (c : K →* (SO T × SO J))
    (hblock : ∀ k : K, (f k.val : M) = orthogonalProductBlockMatrix (c k)) :
    let A := Subgroup.centralizer (exponentialSubgroup («M» := I) a.toSubmodule : Set G)
    (∀ g, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices e) ∧
      (∀ t : J → ℝ, ∃ g : A, (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal e t) ∧
      Finite ↥(A ⊓ K) := by
  classical
  intro A
  let D := matrixGroupLieDifferential f hf
  have hDi : Function.Injective D := by
    intro v w h
    apply d.injective
    exact Subtype.ext ((hd v).trans (h.trans (hd w).symm))
  have hA : A = Subgroup.centralizer (lieGroupExp («I» := I) '' (a : Set 𝔤)) := by
    have ha : (a.toSubmodule : Set 𝔤) = (a : Set 𝔤) := rfl
    simpa only [A, exponentialSubgroup, ha] using
      Subgroup.centralizer_closure (lieGroupExp («I» := I) '' (a : Set 𝔤))
  have hDRange : Set.range (fun H : a ↦ D (H : 𝔤)) =
      Set.range (fun t : J → ℝ ↦ Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e t)
        (orthogonalProductSplitDiagonal e t)ᵀ 0) := by
    ext X
    constructor
    · rintro ⟨H, rfl⟩
      exact ⟨x H, (hx H).symm.trans (hd H)⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨H, rfl⟩ := x.surjective t
      exact ⟨H, (hd H).symm.trans (hx H)⟩
  obtain ⟨hm, hdir⟩ :=
    orthogonalSplitCartan_preimage_and_directions e A a hA f hf hform hdet hDi hDRange
  refine ⟨hm, hdir, ?_⟩
  let k (m : ↥(A ⊓ K)) : K := ⟨m.val, m.property.2⟩
  have hsign (m : ↥(A ⊓ K)) : ∃ s : J → ℝ, (∀ j, s j ^ 2 = 1) ∧
      (c (k m)).1.val = Matrix.diagonal (Function.extend e s (fun _ ↦ 1)) ∧
      (c (k m)).2.val = Matrix.diagonal s := by
    apply (orthogonalProductBlockMatrix_mem_splitCartanMatrices_iff e _).mp
    rw [← hblock]
    exact (hm m.val).mp m.property.1
  choose s hs hs₁ hs₂ using hsign
  let U : Finset ℝ := {1, -1}
  have hU (m : ↥(A ⊓ K)) (j : J) : s m j ∈ U := by
    have h := hs m j
    have hh : (s m j - 1) * (s m j + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with he | he
    · simp [U, sub_eq_zero.mp he]
    · have hn : s m j = -1 := by linarith
      simp [U, hn]
  let signs (m : ↥(A ⊓ K)) : J → ↥U := fun j ↦ ⟨s m j, hU m j⟩
  apply Finite.of_injective signs
  intro m n he
  have hsigns : s m = s n := funext fun j ↦ congrArg Subtype.val (congrFun he j)
  have hk : c (k m) = c (k n) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [hs₁ m, hs₁ n, hsigns]
    · apply Subtype.ext
      rw [hs₂ m, hs₂ n, hsigns]
  apply Subtype.ext
  apply hfi
  apply Units.ext
  exact (hblock (k m)).trans ((congrArg orthogonalProductBlockMatrix hk).trans (hblock (k n)).symm)

end Langlands.RealCoveringGroups
