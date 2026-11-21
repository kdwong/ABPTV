import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralEvaluationPropagation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCasimirCentral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalMatrixUnitEvaluation

/-! # The trace Casimir on the actual type A scalar principal series -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "E" => (LieGroups.unitsLieAlgebraEquiv (A := M))
local notation "𝔤" => GroupLieAlgebra Iₘ GL
local notation "P[" i "," ν "," roots "]" => smoothFiniteCoinducedSubrepresentation Iₘ i (B).subtype
  (normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
    (Representation.trivial ℂ Unit ℂ) roots ν)
local notation "d[" i "," ν "," roots "]" => differentiatedInducedAction (I := Iₘ) i (B).subtype
  (normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
    (Representation.trivial ℂ Unit ℂ) roots ν)

set_option backward.isDefEq.respectTransparency false in
local instance typeACasimirInducedAddCommGroup {K : Type*} [Monoid K] (ι : K →* GL)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) :
    AddCommGroup (P[ι,ν,roots]).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (P[ι,ν,roots]).toSubmodule

local instance typeACasimirRealEndomorphismAlgebra {V : Type*} [AddCommGroup V] [Module ℂ V] :
    Algebra ℝ (Module.End ℂ V) := Algebra.compHom _ Complex.ofRealHom

/-- The real inducing coordinates determine the diagonal linear character. -/
def typeAMatrixParameter (lam : J → ℝ) : (J → ℝ) →ₗ[ℝ] ℂ :=
  (Algebra.linearMap ℝ ℂ).comp (∑ i, lam i • LinearMap.proj i)

private theorem typeAMatrixParameter_single (lam : J → ℝ) (i : J) :
    typeAMatrixParameter lam (Pi.single i 1) = (lam i : ℂ) := by
  simp [typeAMatrixParameter, Pi.single_apply, mul_ite]

private def typeAMatrixLieActionOfComplexified {L V : Type*} [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] (e : M ≃ₗ⁅ℝ⁆ L)
    (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V) : M →ₗ⁅ℝ⁆ Module.End ℂ V where
  toLinearMap := d.toLinearMap.restrictScalars ℝ ∘ₗ
    TensorProduct.mk ℝ ℂ L 1 ∘ₗ e.toLinearMap
  map_lie' := by
    intro X Y
    change d (1 ⊗ₜ[ℝ] e ⁅X, Y⁆) = ⁅d (1 ⊗ₜ[ℝ] e X), d (1 ⊗ₜ[ℝ] e Y)⁆
    rw [← d.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, e.map_lie]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The real matrix Lie algebra acts by the actual differentiated action
along the real tensors through the units Lie algebra equivalence. -/
def typeASphericalMatrixLieAction {K : Type*} [Monoid K] (ι : K →* GL)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) :
    M →ₗ⁅ℝ⁆ Module.End ℂ (P[ι,ν,roots]).toSubmodule :=
  typeAMatrixLieActionOfComplexified (E).symm (d[ι,ν,roots])

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem typeASphericalMatrixLieAction_apply {K : Type*} [Monoid K] (ι : K →* GL)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) (X : M) :
    typeASphericalMatrixLieAction ι ν roots X = (d[ι,ν,roots]) ((1 : ℂ) ⊗ₜ[ℝ] (E).symm X) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- The actual normalized type A scalar principal series has the trace
Casimir scalar when its acting subgroup is connected and gives the
factorization with the original upper triangular subgroup.

Blueprint: unitary_shimura.type_a_casimir_induction
-/
theorem typeASphericalCasimir_scalar_of_connected
    {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [TopologicalSpace HK] (IK : ModelWithCorners ℝ EK HK) [IK.Boundaryless]
    [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
    [T2Space K] [ConnectedSpace K] (ι : K →* GL) (hi : ContMDiff IK Iₘ ∞ ι)
    (hBK : ∀ g : GL, ∃ (b : B) (k : K), (b : GL) * ι k = g) (lam : J → ℝ) :
    let ν := typeAMatrixParameter lam
    let roots := typeAMatrixPositiveRoots J
    ∀ f : (P[ι,ν,roots]).toSubmodule,
      UniversalEnvelopingAlgebra.lift ℝ (typeASphericalMatrixLieAction ι ν roots)
        (typeAMatrixCasimir J) f =
          (↑(∑ i, (lam i ^ 2 - typeAPositiveRootHalfSum i ^ 2)) : ℂ) • f := by
  intro ν roots f
  let P := P[ι,ν,roots]
  let d := d[ι,ν,roots]
  let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
    (Representation.trivial ℂ Unit ℂ) roots ν
  let χ := ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
  let D₀ := typeASphericalMatrixLieAction ι ν roots
  let D := UniversalEnvelopingAlgebra.lift ℝ D₀
  let F : P.toSubmodule →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ w.val.val 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let κ (X : GroupLieAlgebra IK K) : UniversalEnvelopingAlgebra ℝ M :=
    UniversalEnvelopingAlgebra.ι ℝ ((E) (mfderiv IK Iₘ ι 1 X))
  have hκ (X : GroupLieAlgebra IK K) : D (κ X) = d ((1 : ℂ) ⊗ₜ[ℝ] mfderiv IK Iₘ ι 1 X) := by
    change UniversalEnvelopingAlgebra.lift ℝ D₀ (UniversalEnvelopingAlgebra.ι ℝ _) = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change d ((1 : ℂ) ⊗ₜ[ℝ] (E).symm ((E) (mfderiv IK Iₘ ι 1 X))) = _
    rw [(E).symm_apply_apply]
  have hχ (i : J) : χ (Pi.single i 1) = ((lam i + typeAPositiveRootHalfSum i : ℝ) : ℂ) := by
    have hr := congrArg Complex.ofReal (typeAMatrixPositiveRoots_halfSum_coordinate (J := J) i)
    simp only [LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul] at hr
    change typeAMatrixParameter lam (Pi.single i 1) +
      ((1 / 2 : ℝ) : ℂ) * (((∑ α ∈ typeAMatrixPositiveRoots J, α) (Pi.single i 1) : ℝ) : ℂ) = _
    rw [typeAMatrixParameter_single, hr, Complex.ofReal_add]
  have hdiag (i : J) (w : P.toSubmodule) : F (D₀ (Matrix.single i i 1) w) =
      ((lam i + typeAPositiveRootHalfSum i : ℝ) : ℂ) * F w := by
    have h := typeASphericalDifferentiatedAction_matrixUnit_identity ι ν roots i i le_rfl w
    change F (D₀ (Matrix.single i i 1) w) = χ (if i = i then Pi.single i 1 else 0) * F w at h
    rw [if_pos rfl, hχ] at h
    exact h
  have hup (i j : J) (hij : i < j) (w : P.toSubmodule) : F (D₀ (Matrix.single i j 1) w) = 0 := by
    have h := typeASphericalDifferentiatedAction_matrixUnit_identity ι ν roots i j hij.le w
    change F (D₀ (Matrix.single i j 1) w) = χ (if i = j then Pi.single i 1 else 0) * F w at h
    rwa [if_neg hij.ne, map_zero, zero_mul] at h
  have hvalue (w : P.toSubmodule) :=
    typeAMatrixCasimir_evaluation_of_normalized_diagonal D₀ F lam hdiag hup w
  exact centralElement_smoothFiniteCoinduced_eq_scalar_of_identity_evaluation
    Iₘ IK ι (B).subtype σ hi hBK D.toRingHom κ (typeAMatrixCasimir J)
    (Subalgebra.mem_center_iff.mp (typeAMatrixCasimir_mem_center J)) _ hκ hvalue f

end Langlands.RealCoveringGroups
