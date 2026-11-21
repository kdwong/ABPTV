import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticTableStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootDeterminant
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType

/-! # The rotation level of a determinant half-character -/

noncomputable section

open RootPairing Representation RealCoveringGroup Matrix
open scoped ContDiff Manifold MonoidAlgebra TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {n : ℕ} {E V H : Type*} [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless]

local notation "J" => Fin (n + 1)
local notation "A" => symplecticDiagonalMatrixSubgroup J
local notation "K" => symplecticOrthogonalSubgroup J
variable (D : AlgebraicDoubleCover (Matrix.symplecticGroup (Fin (n + 1)) ℝ) E)
local notation "Kc" => Subgroup.comap D.proj K

variable [ChartedSpace H ↥(Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1))))]
  [LieGroup I ∞ ↥(Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1))))]
  [CompactSpace ↥(Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1))))]
  {R : Type*}

private local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
private local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X
private local instance : LieGroup I (minSmoothness ℝ 3) Kc :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

/-- A determinant half-character has level at most one half along a
family of lifts of normalized symplectic root rotations. -/
theorem typeC_halfDeterminant_pseudospherical_level
    {HK : Type*} [TopologicalSpace HK] {V₀ : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {I₀ : ModelWithCorners ℝ V₀ HK}
    [ChartedSpace HK K] [LieGroup I₀ ∞ K]
    (p : Kc →* K) (hp : ContMDiff I I₀ ∞ p)
    (κ : Kc →* ℂˣ) (hκ : Continuous κ) (ε : Bool)
    (hsq : ∀ g, (κ g : ℂ) ^ 2 =
      if ε then (symplecticCompactDeterminant J (p g) : ℂ)
      else ((symplecticCompactDeterminant J (p g) : ℂ))⁻¹)
    (γ : R → ℝ → Kc) (hγ : ∀ r, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ r))
    (h₀ : ∀ r, γ r 0 = 1)
    (a : R → ℤ) (ha : ∀ r, a r = 0 ∨ a r = 1 ∨ a r = -1)
    (hdet : ∀ r t, (symplecticCompactDeterminant J (p (γ r t)) : ℂ) =
      Complex.exp (-(a r : ℂ) * Complex.I * (t : ℂ)))
    (hsm : IsSmoothFiniteRepresentation (I := I) inferInstance
      (scalarCharacterTwist κ (Representation.trivial ℂ Kc ℂ))) :
    HasRepresentationLevelAtMost inferInstance _ hsm
      (fun r ↦ rootCompactGenerator (γ r) (h₀ r)) (1 / 2) := by
  have h := (hasRepresentationLevelAtMost_halfDeterminant_iff p hp
    (inferInstance : Module.Finite ℂ ℂ) (Representation.trivial ℂ K ℂ)
    (trivialComplexRepresentation_smooth (I := I₀)) κ hκ hsm γ hγ h₀ a hdet ε hsq (1 / 2))
  apply h.mpr
  refine ⟨by positivity, fun r z hz ↦ ?_⟩
  have hz' := (trivialComplexRepresentation_level_zero (I := I₀)
    (fun r ↦ rootCompactGenerator (I := I₀) (p ∘ γ r) (by simp [h₀ r]))).2 r z hz
  have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm hz' (norm_nonneg _))
  rcases ha r with hr | hr | hr <;> cases ε <;> simp [hz0, hr, norm_div]

end Langlands.RealCoveringGroups
