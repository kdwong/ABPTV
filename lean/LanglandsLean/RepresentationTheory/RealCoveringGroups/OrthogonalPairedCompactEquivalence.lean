import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorHighestWeights

/-! # Compact highest-weight equivalence for two paired comparisons -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H K V W J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
  [T2Space K] [ConnectedSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  [Fintype J] [DecidableEq J] [Fintype κ] {opp : J → J}

local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)
local notation "𝔨" => GroupLieAlgebra I K
local notation "𝔨ℂ" => (ℂ ⊗[ℝ] 𝔨)

local instance pairedCompactRegularity : LieGroup I (minSmoothness ℝ 3) K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Two compatible paired realizations with the same highest weight
give equivalent irreducible representations of the connected compact
group, with the specified highest-weight vectors corresponding.

Blueprint: unitary_shimura.orthogonal_paired_compact_equivalence
-/
theorem exists_orthogonalCompactEquiv_of_same_pairedHighestWeight
    (ho : Function.Involutive opp) (h : J → ℝ) (hh : ∀ x, h (opp x) = -h x)
    (hinj : Function.Injective h)
    (p : κ ↪ J) (hp : ∀ i j, p i ≠ opp (p j))
    (hcover : ∀ x, (∃ i, p i = x) ∨ (∃ i, opp (p i) = x) ∨ opp x = x)
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (e e' : 𝔨ℂ ≃ₗ⁅ℂ⁆ L) (Z : κ → 𝔨ℂ)
    (he : ∀ i, e (Z i) = orthogonalPairingRootVector opp ho (p i) (p i))
    (he' : ∀ i, e' (Z i) = orthogonalPairingRootVector opp ho (p i) (p i))
    (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0) (m : κ → ℂ) :
    let A := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    let B := (complexifiedFiniteRepresentationLieHom hW σ hσ).comp e'.symm.toLieHom
    (∀ i, A (orthogonalPairingRootVector opp ho (p i) (p i)) v = m i • v) →
    (∀ i, B (orthogonalPairingRootVector opp ho (p i) (p i)) w = m i • w) →
    (∀ i j, h j < h i → A (orthogonalPairingRootVector opp ho i j) v = 0) →
    (∀ i j, h j < h i → B (orthogonalPairingRootVector opp ho i j) w = 0) →
    ∃ f : ρ.Equiv σ, f v = w := by
  intro A B hvD hwD hvR hwR
  classical
  let R (i : κ) : L := orthogonalPairingRootVector opp ho (p i) (p i)
  let Θ : L ≃ₗ⁅ℂ⁆ L := e.symm.trans e'
  have hΘ (i : κ) : Θ (R i) = R i := by
    change e' (e.symm (R i)) = R i
    have hi : e.symm (R i) = Z i := e.symm_apply_eq.mpr (he i).symm
    rw [hi]
    exact he' i
  let H₀ := orthogonalPairingDiagonal opp ho (fun i ↦ (h i : ℂ)) (by
    intro i
    rw [hh, Complex.ofReal_neg])
  have hH : H₀ = ∑ i, (h (p i) : ℂ) • R i :=
    orthogonalPairingDiagonal_eq_sum_coordinates ho p hp hcover _ _
  have hΘH : Θ H₀ = H₀ := by
    rw [hH, map_sum]
    simp only [map_smul, hΘ]
  let D := (complexifiedFiniteRepresentationLieHom hW σ hσ).comp e.symm.toLieHom
  have hDB (Y : L) : D Y = B (Θ Y) := by
    change complexifiedFiniteRepresentationLieHom hW σ hσ (e.symm Y) =
      complexifiedFiniteRepresentationLieHom hW σ hσ (e'.symm (e' (e.symm Y)))
    rw [e'.symm_apply_apply]
  let : LieRingModule L V := LieRingModule.compLieHom V A
  let : LieModule ℂ L V := LieModule.compLieHom V A
  let : LieRingModule L W := LieRingModule.compLieHom W D
  let : LieModule ℂ L W := LieModule.compLieHom W D
  let : LieModule.IsIrreducible ℂ L V := isIrreducible_orthogonal_differential hV ρ hρ e
  let : LieModule.IsIrreducible ℂ L W := isIrreducible_orthogonal_differential hW σ hσ e
  have hwD' (i : κ) : D (R i) w = m i • w := by
    rw [hDB, hΘ]
    exact hwD i
  have hdiag (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i) :
      ∃ c : ℂ, ⁅orthogonalPairingDiagonal opp ho a ha, v⁆ = c • v ∧
        ⁅orthogonalPairingDiagonal opp ho a ha, w⁆ = c • w := by
    refine ⟨∑ i, a (p i) * m i, ?_⟩
    rw [orthogonalPairingDiagonal_eq_sum_coordinates ho p hp hcover a ha]
    exact ⟨lie_eq_sum_smul_of_jointEigenvector R (a ∘ p) m v hvD,
      lie_eq_sum_smul_of_jointEigenvector R (a ∘ p) m w hwD'⟩
  let a₁ : L →ₗ[ℂ] V := A.toLinearMap.flip v
  let a₂ : L →ₗ[ℂ] W := B.toLinearMap.flip w
  obtain ⟨f, hf⟩ := exists_orthogonalLieModuleEquiv_of_same_highestWeight ho h hh hinj v w hv hw
    hdiag (by
      dsimp only
      intro α hα Y hY
      change Y ∈ (LieModule.toEnd ℂ L L H₀).eigenspace α at hY
      have hY' : Θ Y ∈ (LieModule.toEnd ℂ L L H₀).eigenspace α := by
        have hb : ⁅H₀, Y⁆ = α • Y := Module.End.mem_eigenspace_iff.mp hY
        apply Module.End.mem_eigenspace_iff.mpr
        change ⁅H₀, Θ Y⁆ = α • Θ Y
        calc
          ⁅H₀, Θ Y⁆ = ⁅Θ H₀, Θ Y⁆ := by rw [hΘH]
          _ = Θ ⁅H₀, Y⁆ := (Θ.map_lie H₀ Y).symm
          _ = _ := by rw [hb, map_smul]
      refine ⟨?_, ?_⟩
      · exact LinearMap.mem_ker.mp
          (orthogonalPairing_positive_eigenspace_le_ker opp ho h hh a₁ hvR α hα hY)
      · change D Y w = 0
        rw [hDB]
        exact LinearMap.mem_ker.mp
          (orthogonalPairing_positive_eigenspace_le_ker opp ho h hh a₂ hwR α hα hY'))
  have hdiff (Y : 𝔨) (u : V) :
      f (finiteRepresentationDifferential hV ρ hρ Y u) =
        finiteRepresentationDifferential hW σ hσ Y (f u) := by
    have heq := f.map_lie (e ((1 : ℂ) ⊗ₜ[ℝ] Y)) u
    change f (complexifiedFiniteRepresentationLieHom hV ρ hρ
      (e.symm (e ((1 : ℂ) ⊗ₜ[ℝ] Y))) u) =
        complexifiedFiniteRepresentationLieHom hW σ hσ
          (e.symm (e ((1 : ℂ) ⊗ₜ[ℝ] Y))) (f u) at heq
    rw [e.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationLieHom_apply] at heq
    simpa only [complexifiedFiniteRepresentationDifferential_tmul, one_smul] using heq
  let fK : ρ.Equiv σ :=
    Representation.Equiv.mk f.toLinearEquiv (fun k ↦ LinearMap.ext fun u ↦
      isIntertwining_of_finiteRepresentationDifferential hV hW ρ σ hρ hσ
        f.toLinearEquiv.toLinearMap hdiff k u)
  exact ⟨fK, hf⟩

end Langlands.RealCoveringGroups
