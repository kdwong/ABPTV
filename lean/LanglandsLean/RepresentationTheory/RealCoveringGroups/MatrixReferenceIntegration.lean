import LanglandsLean.RepresentationTheory.RealCoveringGroups.FaithfulLieHomLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixInverseTransposeDifferential

/-! # The connected matrix group of a transpose-stable Lie algebra -/

noncomputable section

open LieGroups Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℝ
local notation "Iₘ" => 𝓘(ℝ, M)

attribute [local instance] LieRing.ofAssociativeRing
local instance (priority := 2000) referenceMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance referenceMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ _
local instance referenceMatrixRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private def inverseTransposeUnit (x : Mˣ) : Mˣ where
  val := (↑x⁻¹ : M)ᵀ
  inv := (x : M)ᵀ
  val_inv := by rw [← transpose_mul, Units.mul_inv, transpose_one]
  inv_val := by rw [← transpose_mul, Units.inv_mul, transpose_one]

private theorem inverseTransposeUnit_involutive : Function.Involutive
    (inverseTransposeUnit (ι := ι)) := by
  intro x
  apply Units.ext
  exact transpose_transpose (x : M)

private def matrixUnitsInverseTranspose : MulAut Mˣ where
  toFun := inverseTransposeUnit
  invFun := inverseTransposeUnit
  left_inv := inverseTransposeUnit_involutive
  right_inv := inverseTransposeUnit_involutive
  map_mul' x y := by
    apply Units.ext
    change (↑((x * y)⁻¹) : M)ᵀ = (↑x⁻¹ : M)ᵀ * (↑y⁻¹ : M)ᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul]

private theorem contMDiff_matrixUnitsInverseTranspose :
    ContMDiff Iₘ Iₘ ∞ (matrixUnitsInverseTranspose (ι := ι)) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  let T := (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
  change ContMDiff Iₘ Iₘ ∞ (fun x : Mˣ ↦ T (↑x⁻¹ : M))
  exact T.contDiff.contMDiff.comp
    (Units.contMDiff_val.comp (contMDiff_inv Iₘ ∞))

private theorem unitsLieAlgebraEquiv_inverseTranspose_differential
    (v : GroupLieAlgebra Iₘ Mˣ) :
    unitsLieAlgebraEquiv (A := M)
      (homLieDifferential (I := Iₘ) (J := Iₘ) matrixUnitsInverseTranspose.toMonoidHom v) =
        -(unitsLieAlgebraEquiv (A := M) v)ᵀ := by
  let τ := matrixUnitsInverseTranspose (ι := ι)
  let T := (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hu (z : GroupLieAlgebra Iₘ Mˣ) : unitsLieAlgebraEquiv (A := M) z =
      mfderiv Iₘ Iₘ (fun x : Mˣ ↦ (x : M)) 1 z :=
    DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := M)) z
  rw [hu, hu]
  exact mfderiv_comp_inv_linear (I := Iₘ) (fun x : Mˣ ↦ (x : M)) Units.contMDiff_val T
    τ contMDiff_matrixUnitsInverseTranspose (map_one τ) (fun _ ↦ rfl) v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- A matrix Lie algebra stable under negative transpose has a connected
faithful realization whose involution and Lie differential are the
specified ones.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_matrixReferenceIntegration
    (l : LieSubalgebra ℝ M) (ξ : l ≃ₗ⁅ℝ⁆ l)
    (hξ : ∀ X : l, (ξ X : M) = -(X : M)ᵀ) :
    let u := unitsLieAlgebraEquiv (A := M)
    let s := l.comap u.toLieHom
    ∃ C : LieSubalgebraIntegration s,
      let I := 𝓘(ℝ, lieSubalgebraModelSubmodule s)
      let R := C.presentation.toMonoidHom
      ∃ (d : GroupLieAlgebra I C.Carrier ≃ₗ⁅ℝ⁆ l) (θ : MulAut C.Carrier),
        (∀ v, (d v : M) = u (homLieDifferential (I := I) (J := Iₘ) R v)) ∧
        ContMDiff I I ∞ θ ∧ Function.Involutive θ ∧
        (∀ x, (R (θ x) : M) = (↑((R x)⁻¹) : M)ᵀ) ∧
        ∀ v, d (homLieDifferential (I := I) (J := I) θ.toMonoidHom v) = ξ (d v) := by
  intro u s
  obtain ⟨C⟩ := nonempty_lieSubalgebraIntegration s
  let I := 𝓘(ℝ, lieSubalgebraModelSubmodule s)
  let R := C.presentation.toMonoidHom
  have hR : ContMDiff I Iₘ ∞ R := C.presentation.contMDiff
  let : CompleteSpace (lieSubalgebraModelSubmodule s) := FiniteDimensional.complete ℝ _
  let d₀ := matrixGroupLieDifferential R hR
  have hm (v : GroupLieAlgebra I C.Carrier) :
      homLieDifferential (I := I) (J := Iₘ) R v ∈ C.presentation.lieAlgebra := ⟨v, rfl⟩
  have hm' (v : GroupLieAlgebra I C.Carrier) : d₀ v ∈ l := by
    have h := hm v
    rw [C.lieAlgebra_eq] at h
    exact h
  let d₁ : GroupLieAlgebra I C.Carrier →ₗ⁅ℝ⁆ l :=
    { toFun := fun v ↦ ⟨d₀ v, hm' v⟩
      map_add' := fun x y ↦ Subtype.ext (map_add d₀ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul d₀ c x)
      map_lie' := fun {x y} ↦ Subtype.ext (d₀.map_lie x y) }
  have hbi : Function.Bijective d₁ := by
    constructor
    · intro v w h
      apply C.presentation.homLieDifferential_injective
      apply u.injective
      exact congrArg Subtype.val h
    · intro X
      have h : u.symm (X : M) ∈ C.presentation.lieAlgebra := by
        rw [C.lieAlgebra_eq]
        change u (u.symm (X : M)) ∈ l
        simpa only [LieEquiv.apply_symm_apply] using X.property
      obtain ⟨v, hv⟩ := (C.presentation.mem_lieAlgebra _).mp h
      exact ⟨v, Subtype.ext ((congrArg u hv).trans (u.apply_symm_apply _))⟩
  let d := LieEquiv.ofBijective d₁ hbi
  let τ := matrixUnitsInverseTranspose (ι := ι)
  let r := τ.toMonoidHom.comp R
  have hr : ContMDiff I Iₘ ∞ r := contMDiff_matrixUnitsInverseTranspose.comp hR
  let φ := d.symm.toLieHom.comp (ξ.toLieHom.comp d.toLieHom)
  have hφ' (v : GroupLieAlgebra I C.Carrier) : d (φ v) = ξ (d v) :=
    d.apply_symm_apply _
  have hφ (v : GroupLieAlgebra I C.Carrier) :
      homLieDifferential (I := I) (J := Iₘ) R (φ v) =
        homLieDifferential (I := I) (J := Iₘ) r v := by
    apply u.injective
    change u (homLieDifferential (I := I) (J := Iₘ) R (φ v)) =
      u (homLieDifferential (I := I) (J := Iₘ) (τ.toMonoidHom.comp R) v)
    rw [homLieDifferential_comp R τ.toMonoidHom hR contMDiff_matrixUnitsInverseTranspose,
      ContinuousLinearMap.comp_apply, unitsLieAlgebraEquiv_inverseTranspose_differential]
    change (d (φ v) : M) = -(d v : M)ᵀ
    rw [hφ']
    exact hξ _
  obtain ⟨q, hq, he, hd⟩ :=
    exists_smoothHom_lift_of_injective R hR C.presentation.injective r hr φ hφ
  have hqR (x : C.Carrier) : R (q x) = τ (R x) := DFunLike.congr_fun he x
  have hinv : Function.Involutive q := by
    intro x
    apply C.presentation.injective
    rw [hqR, hqR]
    exact inverseTransposeUnit_involutive _
  let θ : MulAut C.Carrier :=
    { toFun := q, invFun := q, left_inv := hinv, right_inv := hinv, map_mul' := q.map_mul }
  refine ⟨C, d, θ, fun _ ↦ rfl, hq, hinv, ?_, ?_⟩
  · intro x
    exact congrArg Units.val (hqR x)
  · intro v
    change d (homLieDifferential (I := I) (J := I) q v) = ξ (d v)
    rw [hd]
    exact hφ' v

end Langlands.RealCoveringGroups
