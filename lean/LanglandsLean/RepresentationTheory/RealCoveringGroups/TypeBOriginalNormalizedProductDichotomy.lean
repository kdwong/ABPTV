import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalProductDichotomy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalProjectedRootRotations

/-! The factor dichotomy for the original normalized type B root family. -/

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

local instance normalizedDichotomyRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T
local instance normalizedDichotomyScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T
local instance normalizedDichotomyTensorGroup (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

variable {n : ℕ} {L R V W Z H G E X : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {IG : ModelWithCorners ℝ E X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]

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

local instance normalizedDichotomyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance normalizedDichotomyTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ E)
local instance (priority := 2000) normalizedDichotomyMatrixTopology : TopologicalSpace M₀ :=
  let N : NormedAddCommGroup M₀ := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance normalizedDichotomyMatrixComplete : CompleteSpace M₀ :=
  FiniteDimensional.complete ℝ _

variable
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The normalized original root family itself supplies the reference curves.
Thus the petite factor dichotomy follows from the original root-level bound
and Cartan occurrence, without any additional plane-bound hypotheses. -/
theorem typeBOriginalProduct_petite_factor_dichotomy_of_normalized_roots
    (hn : 1 ≤ n) [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB Jᵣ ℝ)]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
    (hpL : IsCoveringMap
      (CL.proj : L → Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (ER : R ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    [IsIrreducible ρ] [IsIrreducible σ]
    (δ : Representation ℂ H Z) (i : H →* L × R) (m : H)
    (hm : i m = (CL.z, 1)) (hδ : δ m = 1)
    (f : IntertwiningMap
      ((Representation.tprod (ρ.comp (MonoidHom.fst L R))
        (σ.comp (MonoidHom.snd L R))).comp i) δ) (hf : f ≠ 0)
    (hg : (Representation.tprod (ρ.comp (MonoidHom.fst L R))
      (σ.comp (MonoidHom.snd L R))) (CL.z, CR.z) = -1)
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
    (hdf₀ : ∀ X, matrixGroupLieDifferential f₀ hf₀ X = (D₀ X : M₀)) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    let π := Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (j : L × R →* G)
      (hblock : ∀ k, (f₀ (j k) : M₀) =
        orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2))
      (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
      (γ : a.root → ℝ → L × R)
      (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := (Iₗ).prod Iᵣ)
        a j θ hθ hθi α (φ α))
      (hγ : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := (Iₗ).prod Iᵣ) j (φ α) (γ α))
      (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ)
      (hπ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) inferInstance π),
      (∀ α z, (imaginaryFiniteRepresentationDifferential inferInstance π hπ
        (rootCompactGenerator (γ α) (hγ α).2.1)).HasEigenvalue z → ‖z‖ ≤ 2) →
      ρ CL.z = 1 ∧ CR.IsGenuine σ ∧
      ∃ fS : Uₗ,
        HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
          (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ)
            (typeACoveredCompactPlaneRotation CL' hpL' fS)
            (typeACoveredCompactPlaneRotation_zero CL' hpL' fS)) 1 ∧
        ((ρ = 1 ∧ HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
          (fun fR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
            (typeACoveredCompactPlaneRotation CR hpR fR)
            (typeACoveredCompactPlaneRotation_zero CR hpR fR)) (3 / 2)) ∨
         HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
          (fun fR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
            (typeACoveredCompactPlaneRotation CR hpR fR)
            (typeACoveredCompactPlaneRotation_zero CR hpR fR)) (1 / 2)) := by
  intro CL' hpL' π
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro j hblock φ γ hφ hγ hρ hσ hπ hbound
  let j₀ : Jᵣ := ⟨0, by omega⟩
  let j₁ : Jᵣ := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := fun he ↦ (by norm_num : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
  obtain ⟨q₀, _, _⟩ := exists_typeA_planeIndexEquiv j₀ j₁ hne
  let idG := MonoidHom.id G
  have hid (X : 𝔤) : LieGroups.homLieDifferential (I := IG) (J := IG) idG X = X :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := IG) (G := G)) X
  have hidS : Function.Surjective (LieGroups.homLieDifferential (I := IG) (J := IG) idG) :=
    fun X ↦ ⟨X, hid X⟩
  have hDf (X : 𝔤) : matrixGroupLieDifferential f₀ hf₀ X =
      (D₀ (LieGroups.homLieDifferential (I := IG) (J := IG) idG X) : M₀) := by
    rw [hid, hdf₀]
  obtain ⟨eL, eS, eR, hlong, hshort⟩ := exists_typeB_referenceCompactCurves
    j a θ hθ hθi hneg φ hφ γ hγ D₀ hDθ x hx u hu q₀
    idG contMDiff_id Function.injective_id hidS f₀ hf₀ hDf
    (fun α t ↦ j (γ α t)) (fun _ _ ↦ rfl)
    (fun α t ↦ (CL.proj (γ α t).1, CR.proj (γ α t).2))
    (fun α t ↦ hblock (γ α t))
  exact typeBOriginalProduct_petite_factor_dichotomy CL hpL CR hpR ER hzER hxER
    ρ σ δ i m hm hδ f hf hg γ (fun α ↦ (hγ α).2.1)
    eL eS eR hlong hshort hρ hσ hπ (fun α ↦ (hγ α).1) hbound

end Langlands.RealCoveringGroups
