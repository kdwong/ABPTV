import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealCentralTraceFactorization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealTraceCharacterComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteScalarDeterminantSubgroup

/-!
# Finiteness of the original central common kernel

Actual differential trace factorization gives determinant one on the
original common kernel. Original irreducible central actions and joint
faithfulness then give finiteness. The full original Lie centre is used.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance finiteCommonKernelRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Real scalar actions on the whole infinitesimal centre and the actual
source differential faithfulness make the original central common kernel
finite when the target original irreducible family is jointly faithful.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finite_central_common_kernel_of_real_infinitesimal_scalars
    {E H G ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G] [ConnectedSpace G]
    [Finite ι] [Finite κ] (n : ι → ℕ) (m : κ → ℕ)
    (hn : ∀ i, 0 < n i) (hm : ∀ j, 0 < m j)
    (ρ : ∀ i, G →* (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ, Matrix (Fin (n i)) (Fin (n i)) ℂ) ∞ (ρ i))
    (σ : ∀ j, G →* (Matrix (Fin (m j)) (Fin (m j)) ℂ)ˣ)
    (hσ : ∀ j, ContMDiff I 𝓘(ℝ, Matrix (Fin (m j)) (Fin (m j)) ℂ) ∞ (σ j))
    (π : ∀ j, Representation ℂ G (Fin (m j) → ℂ))
    (hπ : ∀ j g v, π j g v = (σ j g : Matrix (Fin (m j)) (Fin (m j)) ℂ) *ᵥ v)
    [∀ j, Representation.IsIrreducible (π j)]
    (hsum : (LieAlgebra.center ℝ (GroupLieAlgebra I G)).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊤)
    (hfaith : ∀ X : GroupLieAlgebra I G,
      (∀ i, LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom (ρ i) (hρ i) X) = 0) → X = 0)
    (hρZ : ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G), ∀ i,
      ∃ r : ℝ, LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom (ρ i) (hρ i) Z) =
        (r : ℂ) • (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ))
    (hσZ : ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G), ∀ j,
      ∃ r : ℝ, LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom (σ j) (hσ j) Z) =
        (r : ℂ) • (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ))
    (S : Subgroup G) (hS : S ≤ Subgroup.center G)
    (hkill : ∀ x : S, ∀ i, ρ i (x : G) = 1)
    (hjoint : Function.Injective (fun x : S ↦ fun j ↦ σ j (x : G))) : Finite S := by
  let Dρ (i : ι) :=
    (LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin (n i)) (Fin (n i)) ℂ)).toLieHom.comp
      (LieGroups.homLieHom (ρ i) (hρ i))
  let Dσ (j : κ) :=
    (LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin (m j)) (Fin (m j)) ℂ)).toLieHom.comp
      (LieGroups.homLieHom (σ j) (hσ j))
  have hdet (x : S) (j : κ) : (σ j (x : G) : Matrix (Fin (m j)) (Fin (m j)) ℂ).det = 1 := by
    obtain ⟨Λ, hΛ⟩ := exists_real_matrix_trace_factorization_of_central_scalars
      n (m j) hn Dρ (Dσ j) hsum hfaith hρZ (fun Z hZ ↦ hσZ Z hZ j)
    exact matrix_det_eq_one_on_common_kernel_of_real_trace_factorization I n (m j)
      ρ hρ (σ j) (hσ j) Λ hΛ (x : G) (hkill x)
  let (j : κ) : NeZero (m j) := ⟨Nat.ne_of_gt (hm j)⟩
  have hfaithπ : Function.Injective (fun x : S ↦ fun j ↦ π j (x : G)) := by
    intro x y hxy
    apply hjoint
    funext j
    apply Units.ext
    apply (Matrix.toLinAlgEquiv' : Matrix (Fin (m j)) (Fin (m j)) ℂ ≃ₐ[ℂ]
      Module.End ℂ (Fin (m j) → ℂ)).injective
    apply LinearMap.ext
    intro v
    change (σ j (x : G) : Matrix (Fin (m j)) (Fin (m j)) ℂ) *ᵥ v =
      (σ j (y : G) : Matrix (Fin (m j)) (Fin (m j)) ℂ) *ᵥ v
    rw [← hπ, ← hπ]
    exact congrArg (fun A : Module.End ℂ (Fin (m j) → ℂ) ↦ A v) (congrFun hxy j)
  have hdetπ (x : S) (j : κ) : LinearMap.det (π j (x : G)) = 1 := by
    have heq : π j (x : G) = Matrix.toLin'
        (σ j (x : G) : Matrix (Fin (m j)) (Fin (m j)) ℂ) := by
      apply LinearMap.ext
      intro v
      exact hπ j (x : G) v
    rw [heq, LinearMap.det_toLin', hdet x j]
  exact finite_central_subgroup_of_irreducible_det_eq_one
    (fun j ↦ Fin (m j) → ℂ) π S hS hfaithπ hdetπ

end Langlands.RealCoveringGroups
