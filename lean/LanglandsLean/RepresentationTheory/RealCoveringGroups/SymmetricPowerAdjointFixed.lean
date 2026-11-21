import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjointDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility

/-! # Fixed tensors of the complexified adjoint action -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance symmetricAdjointRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H G F J K B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [TopologicalSpace J] {IK : ModelWithCorners ℝ F J} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace J K] [LieGroup IK ∞ K]
  [BoundarylessManifold IK K] [T2Space K] [ConnectedSpace K]
  [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- An infinitesimally invariant symmetric tensor is fixed by the connected Lie group.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_symmetricPower_complexifiedAdjoint_with_fixed_tensors
    (r : G →* Bˣ) (hr : ContMDiff I 𝓘(ℝ, B) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, B)) r))
    (j : K →* G) (hj : ContMDiff IK I ∞ j) (n : ℕ) :
    let g := ℂ ⊗[ℝ] GroupLieAlgebra I G
    let adj := complexifiedGroupAdjoint (I := I) j
    ∃ R : Representation ℂ K (Sym[ℂ]^n g),
      (∀ k (x : Fin n → g), R k (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ (adj k ∘ x)) ∧
      ∀ a : Sym[ℂ]^n g,
        (∀ X : g, ∃ D : Module.End ℂ (Sym[ℂ]^n g),
          (∀ x : Fin n → g, D (SymmetricPower.tprod ℂ x) =
            ∑ i, SymmetricPower.tprod ℂ (Function.update x i ⁅X, x i⁆)) ∧ D a = 0) →
        ∀ k : K, R k a = a := by
  classical
  intro g adj
  obtain ⟨hA, hα⟩ := isSmoothFiniteRepresentation_complexifiedGroupAdjoint (I := I) (IK := IK) j hj
  obtain ⟨R, hR⟩ := exists_symmetricPower_representation adj n
  obtain ⟨hS, hs⟩ := isSmoothFiniteRepresentation_symmetricPower adj n hA hα R hR
  let : Module ℝ (Sym[ℂ]^n g) := Module.restrictScalars ℝ ℂ (Sym[ℂ]^n g)
  let : IsScalarTower ℝ ℂ (Sym[ℂ]^n g) := IsScalarTower.restrictScalars ℝ ℂ (Sym[ℂ]^n g)
  refine ⟨R, hR, fun a ha ↦ fixed_of_finiteRepresentationDifferential_eq_zero hS R hs a ?_⟩
  intro X
  let Z : g := (1 : ℂ) ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := I) j X
  obtain ⟨D, hD, hz⟩ := ha Z
  have he : finiteRepresentationDifferential hS R hs X = D := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) g)
    intro x
    rw [finiteRepresentationDifferential_symmetricPower adj hA hα n R hR hS hs, hD]
    apply Finset.sum_congr rfl
    intro i _
    have hh : finiteRepresentationDifferential hA adj hα X (x i) = ⁅Z, x i⁆ :=
      finiteRepresentationDifferential_complexifiedGroupAdjoint r hr hri j hj hA hα X (x i)
    rw [hh]
  rw [he, hz]

end Langlands.RealCoveringGroups
