import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCompactPseudosphericalRight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCompactSpinTarget

/-! Original normalized pseudospherical compact types are spin or half-spin targets. -/

noncomputable section

open Matrix Module Representation RealCoveringGroup LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley

local instance normalizedSpinTargetRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T
local instance normalizedSpinTargetScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T

variable {n : ℕ} {L R K Z H G E X EK HK : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R]
  [T2Space R] [ConnectedSpace R]
  [AddCommGroup Z] [Module ℂ Z] [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {IG : ModelWithCorners ℝ E X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]

local notation "J₀" => Unit ⊕ Fin (n + 1)
local notation "Jₗ" => Fin (n + 2)
local notation "Jᵣ" => Fin (n + 1)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)
local notation "𝔤" => GroupLieAlgebra IG G
local notation "M₀" => Matrix (J₀ ⊕ Jᵣ) (J₀ ⊕ Jᵣ) ℝ

local instance normalizedSpinTargetRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance normalizedSpinTargetTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ E)
local instance (priority := 2000) normalizedSpinTargetMatrixTopology : TopologicalSpace M₀ :=
  let N : NormedAddCommGroup M₀ := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance normalizedSpinTargetMatrixComplete : CompleteSpace M₀ :=
  FiniteDimensional.complete ℝ _

local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ
  (fun _ : Fin (n + 1) ↦ ((-1 : ℝ) : ℂ))
local notation "b꜀" => Pi.basisFun ℂ (Fin (n + 1))

private theorem normalizedSpinTargetCoordinateOrtho (i j : Jᵣ) (hij : i ≠ j) :
    Q꜀.IsOrtho (b꜀ i) (b꜀ j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

variable
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- In odd right dimension, the original normalized-root half-level bound
and inducing occurrence identify the original compact representation with
the explicit right spin target; no tensor factors are assumed. -/
theorem typeBOriginalCompact_pseudospherical_equiv_spin_of_normalized_roots
    (ho : Odd (Fintype.card Jᵣ)) (hn : 1 ≤ n) [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB Jᵣ ℝ)]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup J₀ ℝ))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup Jᵣ ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup Jᵣ ℝ))
    (ER : R ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))
    (e : L × R ≃ₜ* K) (τ : FDRep ℂ K) [IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
    (q : H →* K) (hq : Function.Injective q) (m : H) (hm : q m = e (CL.z, 1))
    (δ : Representation ℂ H Z) (hδ : ¬ Module.End.HasEigenvalue (δ m) (-1))
    (f : IntertwiningMap (τ.ρ.comp q) δ) (hf : f ≠ 0)
    (w : K) (hw : e (CL.z, CR.z) = w) (hg : τ.ρ w = -1)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (D₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' J₀ Jᵣ ℝ)
    (hDθ : ∀ X, (D₀ (mulAutDifferential θ hθ hθi X) : M₀) = -(D₀ X : M₀)ᵀ)
    (x : a ≃ₗ[ℝ] (Jᵣ → ℝ))
    (hx : ∀ X : a, (D₀ (X : 𝔤) : M₀) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB Jᵣ ℝ)).root)
    (hu : ∀ (α : a.root) (X : a), α.1 X = (u α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (f₀ : G →* M₀ˣ) (hf₀ : ContMDiff IG 𝓘(ℝ, M₀) ∞ f₀)
    (hdf₀ : ∀ X, matrixGroupLieDifferential f₀ hf₀ X = (D₀ X : M₀))
    (j : K →* G)
    (hblock : ∀ k, (f₀ (j (e k)) : M₀) =
      orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (γ : a.root → ℝ → K)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a j θ hθ hθi α (φ α))
    (hγ : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) j (φ α) (γ α))
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance τ.ρ hτ
      (fun α ↦ rootCompactGenerator (γ α) (hγ α).2.1) (1 / 2)) :
    Nonempty (Representation.Equiv τ.ρ
      (((typeBRightOddCliffordExteriorEquiv («J» := Jᵣ) ho).toAlgHom.toMonoidHom.comp
        (typeBRightComplexCliffordHom ER.toMulEquiv)).comp
          ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom))) := by
  let CL' := typeBPositiveCoordinateCover CL
  let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨σ, hiσ, hσ, hgR, hhalf, ⟨F⟩⟩ :=
    exists_typeBOriginalCompact_pseudospherical_right_factor
      hn CL hpL CR hpR e τ hτ q hq m hm δ hδ f hf w hw hg
      a θ hθ hθi hneg D₀ hDθ x hx u hu f₀ hf₀ hdf₀ j hblock φ γ hφ hγ hlevel
  letI : IsIrreducible σ.ρ := hiσ
  exact typeBOriginalCompact_right_half_level_equiv_spin CR hpR ER hzER hxER ho
    e.toMulEquiv τ.ρ σ.ρ hgR F hσ hhalf

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- In even right dimension, the original normalized-root half-level bound
and inducing occurrence identify the original compact representation with
one of the two explicit right half-spin targets; no tensor factors are assumed. -/
theorem typeBOriginalCompact_pseudospherical_equiv_halfSpin_of_normalized_roots
    (he : Even (Fintype.card Jᵣ)) (hn : 1 ≤ n) [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB Jᵣ ℝ)]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup J₀ ℝ))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup Jᵣ ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup Jᵣ ℝ))
    (ER : R ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))
    (e : L × R ≃ₜ* K) (τ : FDRep ℂ K) [IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
    (q : H →* K) (hq : Function.Injective q) (m : H) (hm : q m = e (CL.z, 1))
    (δ : Representation ℂ H Z) (hδ : ¬ Module.End.HasEigenvalue (δ m) (-1))
    (f : IntertwiningMap (τ.ρ.comp q) δ) (hf : f ≠ 0)
    (w : K) (hw : e (CL.z, CR.z) = w) (hg : τ.ρ w = -1)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (D₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' J₀ Jᵣ ℝ)
    (hDθ : ∀ X, (D₀ (mulAutDifferential θ hθ hθi X) : M₀) = -(D₀ X : M₀)ᵀ)
    (x : a ≃ₗ[ℝ] (Jᵣ → ℝ))
    (hx : ∀ X : a, (D₀ (X : 𝔤) : M₀) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB Jᵣ ℝ)).root)
    (hu : ∀ (α : a.root) (X : a), α.1 X = (u α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (f₀ : G →* M₀ˣ) (hf₀ : ContMDiff IG 𝓘(ℝ, M₀) ∞ f₀)
    (hdf₀ : ∀ X, matrixGroupLieDifferential f₀ hf₀ X = (D₀ X : M₀))
    (j : K →* G)
    (hblock : ∀ k, (f₀ (j (e k)) : M₀) =
      orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (γ : a.root → ℝ → K)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a j θ hθ hθi α (φ α))
    (hγ : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) j (φ α) (γ α))
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance τ.ρ hτ
      (fun α ↦ rootCompactGenerator (γ α) (hγ α).2.1) (1 / 2)) :
    ∃ ε : ℂ, ε * ε = 1 ∧ Nonempty (Representation.Equiv τ.ρ
      (((evenCliffordVolumeAction Q꜀ b꜀ normalizedSpinTargetCoordinateOrtho
        (typeBRightEvenCliffordExteriorEquiv («J» := Jᵣ) he) ε).toMonoidHom.comp
          (typeBRightComplexCliffordHom ER.toMulEquiv)).comp
            ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom))) := by
  let CL' := typeBPositiveCoordinateCover CL
  let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨σ, hiσ, hσ, hgR, hhalf, ⟨F⟩⟩ :=
    exists_typeBOriginalCompact_pseudospherical_right_factor
      hn CL hpL CR hpR e τ hτ q hq m hm δ hδ f hf w hw hg
      a θ hθ hθi hneg D₀ hDθ x hx u hu f₀ hf₀ hdf₀ j hblock φ γ hφ hγ hlevel
  letI : IsIrreducible σ.ρ := hiσ
  exact typeBOriginalCompact_right_half_level_equiv_halfSpin CR hpR ER hzER hxER he
    e.toMulEquiv τ.ρ σ.ρ hgR F hσ hhalf

end Langlands.RealCoveringGroups
