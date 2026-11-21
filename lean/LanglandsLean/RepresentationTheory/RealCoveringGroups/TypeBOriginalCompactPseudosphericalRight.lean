import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCompactPetiteFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizedPseudosphericalFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorTrivialFactor

/-! The right factor of an original genuine pseudospherical compact representation. -/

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

local instance originalPseudosphericalRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T
local instance originalPseudosphericalScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T
local instance originalPseudosphericalTensorGroup (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

variable {n : ℕ} {L R K Z H G E X EK HK : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R]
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

local instance originalPseudosphericalRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalPseudosphericalTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ E)
local instance (priority := 2000) originalPseudosphericalMatrixTopology : TopologicalSpace M₀ :=
  let N : NormedAddCommGroup M₀ := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance originalPseudosphericalMatrixComplete : CompleteSpace M₀ :=
  FiniteDimensional.complete ℝ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- A genuine pseudospherical representation of the original compact group
containing the inducing type is equivalent, on its actual carrier, to a
right-factor representation of half-level. The original root rotations
supply the bound, and no chosen tensor decomposition is assumed. -/
theorem exists_typeBOriginalCompact_pseudospherical_right_factor
    (hn : 1 ≤ n) [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB Jᵣ ℝ)]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup J₀ ℝ))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup Jᵣ ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup Jᵣ ℝ))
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
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∃ σ : FDRep ℂ R, IsIrreducible σ.ρ ∧
      ∃ hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ.ρ,
      CR.IsGenuine σ.ρ ∧
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ.ρ hσ
        (fun fR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation CR hpR fR)
          (typeACoveredCompactPlaneRotation_zero CR hpR fR)) (1 / 2) ∧
      Nonempty (Representation.Equiv (τ.ρ.comp e.toMulEquiv.toMonoidHom)
        (σ.ρ.comp (MonoidHom.snd L R))) := by
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨ρ, σ, hiρ, hiσ, hρ, hσ, F, hπ, hπlevel⟩ :=
    exists_typeBOriginalCompactProduct_factors_with_level CL hpL CR hpR e τ hτ
      γ (fun α ↦ (hγ α).1) (fun α ↦ (hγ α).2.1) (1 / 2) hlevel
  letI : IsIrreducible ρ.ρ := hiρ
  letI : IsIrreducible σ.ρ := hiσ
  let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R))
    (σ.ρ.comp (MonoidHom.snd L R))
  let q' := e.symm.toMulEquiv.toMonoidHom.comp q
  have hm' : q' m = (CL.z, 1) := by
    change e.symm (q m) = (CL.z, 1)
    rw [hm, e.symm_apply_apply]
  have hδ' : δ m = 1 := inducing_short_endpoint_eq_one_of_compact_equiv
    e.toMulEquiv q hq CL.z CL.z_mul_z m hm δ hδ
  let f' := cartanIntertwiner_pullback_compact_equiv e.toMulEquiv τ.ρ π F q δ f
  have hf' : f' ≠ 0 := cartanIntertwiner_pullback_compact_equiv_ne_zero
    e.toMulEquiv τ.ρ π F q δ f hf
  have hg' : π (CL.z, CR.z) = -1 :=
    scalar_neg_one_pullback_compact_equiv e.toMulEquiv τ.ρ π F _ w hw hg
  have hnorm (α : a.root) := normalizedRootData_pullback_compact_equiv
    (IG := IG) (IK := IK) (IP := (Iₗ).prod Iᵣ) e j a θ hθ hθi α (φ α) (γ α) (hφ α) (hγ α)
  obtain ⟨htriv, hgR, hhalf⟩ :=
    typeBOriginalProduct_pseudospherical_factors_of_normalized_roots
      hn CL hpL CR hpR ρ.ρ σ.ρ δ q' m hm' hδ' f' hf' hg'
      a θ hθ hθi hneg D₀ hDθ x hx u hu f₀ hf₀ hdf₀
      (j.comp e.toMulEquiv.toMonoidHom) hblock φ (fun α t ↦ e.symm (γ α t))
      (fun α ↦ (hnorm α).1) (fun α ↦ (hnorm α).2) hρ hσ hπ hπlevel.2
  obtain ⟨Eright⟩ := exists_tensorEquiv_comp_of_trivial_left
    (MonoidHom.fst L R) (MonoidHom.snd L R) ρ.ρ σ.ρ htriv
  exact ⟨σ, hiσ, hσ, hgR, hhalf, ⟨F.symm.trans Eright⟩⟩

end Langlands.RealCoveringGroups
