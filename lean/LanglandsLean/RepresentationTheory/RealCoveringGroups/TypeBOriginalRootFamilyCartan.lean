import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCoordinateCompactProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCompactPetiteFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactGeneration

/-! The actual short endpoint in the original covering Cartan subgroup. -/

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal LieModule Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan

variable {n : ℕ} {V E X H G L R Z EA HA : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] {IG : ModelWithCorners ℝ V X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
  [AddCommGroup Z] [Module ℂ Z]
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "M₀" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "𝔤" => GroupLieAlgebra IG G

local instance originalCartanApplicationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalCartanApplicationTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ V)
local instance (priority := 2000) originalCartanApplicationMatrixTopology : TopologicalSpace M₀ :=
  let N : NormedAddCommGroup M₀ := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance originalCartanApplicationMatrixComplete : CompleteSpace M₀ :=
  FiniteDimensional.complete ℝ _

variable (C : AlgebraicDoubleCover G E)
  (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
  {IK : ModelWithCorners ℝ H H}
  [ChartedSpace H (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]
  [PathConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
  [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
  {B M : Subgroup G}
  [ChartedSpace HA (borelThetaIntersection θ B)]
  [LieGroup IA ∞ (borelThetaIntersection θ B)]

local notation "K̃" => C.preimage (cartanFixedSubgroup θ)
local notation "D" => preimageCover C (cartanFixedSubgroup θ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7500000 in
/-- The original normalized root family constructs the compact product
comparison and identifies its first scalar with the actual prescribed
short-root element of the original covering Cartan. Pseudosphericity
implies that this element acts trivially on the inducing representation. -/
theorem exists_typeBOriginalRootFamily_product_with_cartan_short_endpoint
    (hn : 1 ≤ n) [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB J ℝ)]
    (hC : IsCoveringMap (C.proj : E → G))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (γ : a.root → ℝ → K̃)
    (hF : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (f₀ : G →* M₀ˣ) (hf₀ : ContMDiff IG 𝓘(ℝ, M₀) ∞ f₀)
    (D₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hdf₀ : ∀ X, matrixGroupLieDifferential f₀ hf₀ X = (D₀ X : M₀))
    (hDθ : ∀ X, (D₀ (mulAutDifferential θ hθ hθi X) : M₀) = -(D₀ X : M₀)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (D₀ (X : 𝔤) : M₀) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hu : ∀ (α : a.root) (X : a), α.1 X = (u α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (c : cartanFixedSubgroup θ →*
      (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
    (hc : IsCoveringMap (c : _ → _)) (hcs : Function.Surjective c)
    (hblock : ∀ k : cartanFixedSubgroup θ,
      (f₀ (k : G) : M₀) = orthogonalProductBlockMatrix (c k))
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup T ℝ) L)
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
    (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup T ℝ))
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup J ℝ))
    (α₀ : a.root) (j₀ : J) (hα₀ : ∀ X : a, α₀.1 X = x X j₀)
    (hshort : C.proj (γ α₀ Real.pi : E) ≠ 1)
    (hper : ∀ α,
      let Q := (IsKilling.rootSystem a).posRootForm ℤ
      let Long := ∀ β, Q.rootLength β ≤ Q.rootLength α
      (Long → (γ α (2 * Real.pi) : E) = C.z) ∧
        (¬ Long → (γ α (2 * Real.pi) : E) = 1))
    (δ : Representation ℂ (C.preimage M) Z) (hps : IsPseudosphericalMType hF δ) :
    ∃ e : (L × R) ≃ₜ* K̃,
      (∀ k, c ((D).proj (e k)) = (CL.proj k.1, CR.proj k.2)) ∧
      coveredCartanInclusion hF (prescribedRootElements hF α₀) = e (CL.z, 1) ∧
      e (CL.z, CR.z) = (D).z ∧ δ (prescribedRootElements hF α₀) = 1 := by
  obtain ⟨e, he, hshortE, hdiag⟩ :=
    exists_typeB_coverCompact_product_of_original_coordinates (I := IG) (IK := IK)
      hn C hC θ hθ hθi a hneg φ γ
      (fun α ↦ (hF.2.2.2.2.2 α).1) (fun α ↦ (hF.2.2.2.2.2 α).2.1)
      f₀ hf₀ D₀ hdf₀ hDθ x hx u hu c hc hcs hblock
      CL CR hpL hpR α₀ j₀ hα₀ hshort hper
  have hinj : Function.Injective (coveredCartanInclusion hF) := by
    intro y z hyz
    exact Subtype.ext (congrArg (fun k : K̃ ↦ (k : E)) hyz)
  have hendpoint : coveredCartanInclusion hF (prescribedRootElements hF α₀) =
      γ α₀ Real.pi := Subtype.ext rfl
  have hm : coveredCartanInclusion hF (prescribedRootElements hF α₀) =
      e (CL.z, 1) := hendpoint.trans hshortE.symm
  have hδ := inducing_short_endpoint_eq_one_of_compact_equiv e.toMulEquiv
    (coveredCartanInclusion hF) hinj CL.z CL.z_mul_z (prescribedRootElements hF α₀)
    hm δ (hps.2 α₀)
  exact ⟨e, he, hm, hdiag, hδ⟩

end Langlands.RealCoveringGroups
