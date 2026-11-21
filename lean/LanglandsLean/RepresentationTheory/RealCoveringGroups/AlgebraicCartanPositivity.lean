import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFaithfulRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanRadical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothOneParameterSubgroups
import LieGroups.LinearLieAlgebra
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Geometry.Lie.AutomaticSmoothness
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Positivity of the intrinsic derived Cartan form

The proof uses the trace inner product of a faithful real matrix representation
in which the Lie automorphism is negative transpose. The Killing form is taken
on the original derived ideal.

The home entry is `unitary_shimura.algebraic_cartan_lie_comparison`.
-/

noncomputable section

open LieAlgebra LieModule
open scoped BigOperators InnerProductSpace Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealCoveringGroups

private theorem eq_zero_of_central_derived
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (q : InnerProductSpace.Core ℝ L)
    (hAdj : ∀ x y z : L, q.inner ⁅x, y⁆ z = q.inner y ⁅-(ϑ x), z⁆)
    (x : derivedSeries ℝ L 1) (hx : ∀ y : derivedSeries ℝ L 1, ⁅x, y⁆ = 0) :
    x = 0 := by
  let : InnerProductSpace.Core ℝ L := q
  let : NormedAddCommGroup L := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ L := InnerProductSpace.ofCore inferInstance
  let D : LieIdeal ℝ L := derivedSeries ℝ L 1
  let e := derivedLieEquiv ϑ
  have hmem (y z : L) : ⁅y, z⁆ ∈ D := by
    change ⁅y, z⁆ ∈ ⁅(⊤ : LieIdeal ℝ L), ⊤⁆
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top z)
  have hϑx (w : D) : ⁅e x, w⁆ = 0 := by
    rw [← e.apply_symm_apply w, ← e.map_lie, hx]
    exact e.map_zero
  have hc (y : L) : ⁅(x : L), y⁆ = 0 := by
    let w : D := ⟨⁅(x : L), y⁆, hmem _ _⟩
    have hw : ⁅ϑ (x : L), (w : L)⁆ = 0 :=
      congrArg (fun z : D ↦ (z : L)) (hϑx w)
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [hAdj, neg_lie]
    change ⟪y, -⁅ϑ (x : L), (w : L)⁆⟫_ℝ = 0
    rw [hw, neg_zero, inner_zero_right]
  let f := (innerSL ℝ (x : L)).toLinearMap
  have hD : D.toSubmodule ≤ f.ker := by
    change (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ : LieIdeal ℝ L).toSubmodule ≤ f.ker
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.span_le]
    rintro _ ⟨y, z, rfl⟩
    change ⟪(x : L), ⁅(y : L), (z : L)⁆⟫_ℝ = 0
    rw [real_inner_comm, hAdj, ← lie_skew, hc, neg_zero, inner_zero_right]
  apply Subtype.ext
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hD x.property)

/-- If the adjoint of `ad x` for a positive definite inner product is
`ad (-ϑ x)`, the intrinsic derived Cartan form is positive definite.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem posDef_derived_cartanForm_of_inner
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (q : InnerProductSpace.Core ℝ L)
    (hAdj : ∀ x y z : L, q.inner ⁅x, y⁆ z = q.inner y ⁅-(ϑ x), z⁆) :
    (cartanForm (derivedLieEquiv ϑ)).toQuadraticMap.PosDef := by
  classical
  let : InnerProductSpace.Core ℝ L := q
  let : NormedAddCommGroup L := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ L := InnerProductSpace.ofCore inferInstance
  let D : LieIdeal ℝ L := derivedSeries ℝ L 1
  let e := derivedLieEquiv ϑ
  let : NormedAddCommGroup D := inferInstanceAs (NormedAddCommGroup D.toSubmodule)
  let : InnerProductSpace ℝ D := inferInstanceAs (InnerProductSpace ℝ D.toSubmodule)
  let b := stdOrthonormalBasis ℝ D
  intro x hx
  let T := ad ℝ D x
  let U := ad ℝ D (-e x)
  have htrace : -killingForm ℝ D x (e x) = LinearMap.trace ℝ D (T ∘ₗ U) := by
    rw [killingForm_apply_apply, ← map_neg]
    simp only [T, U, map_neg, LinearMap.comp_neg]
  have hterm (i : Fin (Module.finrank ℝ D)) :
      ⟪b i, (T ∘ₗ U) (b i)⟫_ℝ = ⟪U (b i), U (b i)⟫_ℝ := by
    rw [real_inner_comm]
    change ⟪⁅(x : L), (U (b i) : L)⁆, (b i : L)⟫_ℝ =
      ⟪(U (b i) : L), (U (b i) : L)⟫_ℝ
    exact hAdj _ _ _
  have hU : U ≠ 0 := by
    intro h
    have hcentral (y : D) : ⁅-e x, y⁆ = 0 :=
      DFunLike.congr_fun h y
    have hz := eq_zero_of_central_derived ϑ q hAdj (-e x) hcentral
    exact hx (e.injective ((neg_eq_zero.mp hz).trans e.map_zero.symm))
  have hi : ∃ i, U (b i) ≠ 0 := by
    by_contra! h
    apply hU
    apply b.toBasis.ext
    intro i
    simpa only [b.coe_toBasis, LinearMap.zero_apply] using h i
  change 0 < -killingForm ℝ D x (e x)
  rw [htrace, LinearMap.trace_eq_sum_inner _ b]
  simp only [hterm]
  obtain ⟨i, hi⟩ := hi
  apply (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ real_inner_self_nonneg)).mpr
  exact ⟨i, Finset.mem_univ _, real_inner_self_pos.mpr hi⟩

@[instance_reducible]
private def matrixTraceInnerCore
    {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [Fintype ι] [DecidableEq ι]
    (ρ : L →ₗ⁅ℝ⁆ Matrix ι ι ℝ) (hρ : Function.Injective ρ) :
    InnerProductSpace.Core ℝ L where
  inner x y := (ρ x * (ρ y)ᵀ).trace
  conj_inner_symm x y := by
    change (ρ y * (ρ x)ᵀ).trace = (ρ x * (ρ y)ᵀ).trace
    rw [← Matrix.trace_transpose (ρ y * (ρ x)ᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  re_inner_nonneg x := by
    change 0 ≤ (ρ x * (ρ x)ᵀ).trace
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  add_left x y z := by rw [map_add, add_mul, Matrix.trace_add]
  smul_left x y r := by
    change (ρ (r • x) * (ρ y)ᵀ).trace = r * (ρ x * (ρ y)ᵀ).trace
    rw [map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  definite x hx := by
    apply hρ
    rw [map_zero]
    ext i j
    change ρ x i j = 0
    have hsum : (∑ k, ∑ l, ρ x k l * ρ x k l) = 0 := by
      simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        using hx
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ mul_self_nonneg (ρ x k l))).mp
      hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ ↦ mul_self_nonneg (ρ x i l))).mp hi j (Finset.mem_univ j))

/-- In a faithful real matrix Lie representation in which the original Lie automorphism
acts by negative transpose, the twisted intrinsic Killing form of the actual derived
ideal is positive definite. -/
theorem posDef_derived_cartanForm_of_faithful_matrix
    {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [Fintype ι] [DecidableEq ι] (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (ρ : L →ₗ⁅ℝ⁆ Matrix ι ι ℝ) (hρ : Function.Injective ρ)
    (hϑ : ∀ x, ρ (ϑ x) = -(ρ x)ᵀ) :
    (cartanForm (derivedLieEquiv ϑ)).toQuadraticMap.PosDef := by
  apply posDef_derived_cartanForm_of_inner ϑ (matrixTraceInnerCore ρ hρ)
  intro x y z
  change (ρ ⁅x, y⁆ * (ρ z)ᵀ).trace = (ρ y * (ρ ⁅-(ϑ x), z⁆)ᵀ).trace
  simp only [LieHom.map_lie, map_neg, hϑ, neg_neg, Ring.lie_def, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_transpose, sub_mul, mul_sub, Matrix.trace_sub]
  rw [Matrix.trace_mul_cycle']
  simp only [mul_assoc]

section GroupDifferential

open scoped ContDiff Manifold Matrix.Norms.Operator

local instance cartanPositivityGroupMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ

local instance cartanMatrixCompleteSpace : CompleteSpace M := FiniteDimensional.complete ℝ M

local instance cartanMatrixUnitsChartedSpace : ChartedSpace M Mˣ := Units.instChartedSpace

set_option backward.isDefEq.respectTransparency false in
/-- The differential of an inverse-transpose identity is the
negative-transpose identity on the actual tangent representation.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem matrixLieDifferential_neg_transpose
    {G E : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (R : G →* Mˣ) (hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, M) ∞ R)
    (hRθ : ∀ g, (R (θ g) : M) = (↑((R g)⁻¹) : M)ᵀ)
    (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    let ρ := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom R hR)
    ρ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ (1 : G) v) = -(ρ v)ᵀ := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, M)
  let ρ := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom R hR)
  let w := mfderiv I I θ (1 : G) v
  change ρ w = -(ρ v)ᵀ
  let f (g : G) : M := R g
  let T : M →L[ℝ] M :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hval : ContMDiff J J ∞ (Units.val : Mˣ → M) := Units.contMDiff_val
  have hf : ContMDiff I J ∞ f := hval.comp hR
  have hT : ContMDiff J J ∞ T := T.contDiff.contMDiff
  have hρ_apply (w : GroupLieAlgebra I G) : (mfderiv I J f (1 : G) w : M) = ρ w := by
    have h := mfderiv_comp_apply_of_eq (1 : G)
      (hval.mdifferentiableAt (x := (1 : Mˣ)) (by simp))
      (hR.mdifferentiableAt (x := (1 : G)) (by simp)) (R.map_one) w
    rw [← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val] at h
    exact h
  have hcomp : f ∘ (θ : G → G) = (T ∘ f) ∘ Inv.inv := by
    funext g
    change (R (θ g) : M) = ((R (g⁻¹) : M))ᵀ
    rw [map_inv]
    exact hRθ g
  have hleft := mfderiv_comp_apply_of_eq (1 : G)
    (hf.mdifferentiableAt (x := (1 : G)) (by simp))
    (hθ.mdifferentiableAt (x := (1 : G)) (by simp)) (θ.map_one) v
  have hright := mfderiv_comp_apply_of_eq (1 : G)
    ((hT.comp hf).mdifferentiableAt (x := (1 : G)) (by simp))
    ((contMDiff_inv I ∞).mdifferentiableAt (x := (1 : G)) (by simp)) inv_one v
  have hmiddle := mfderiv_comp_apply_of_eq (1 : G)
    (hT.mdifferentiableAt (x := (1 : M)) (by simp))
    (hf.mdifferentiableAt (x := (1 : G)) (by simp))
    (congrArg (Units.val : Mˣ → M) R.map_one) (-v)
  change (mfderiv I J (f ∘ (θ : G → G)) 1 v : M) = mfderiv I J f 1 w at hleft
  rw [hcomp] at hleft
  rw [GroupLieAlgebra.mfderiv_inv_one_apply] at hright
  rw [mfderiv_eq_fderiv, T.fderiv] at hmiddle
  calc
    ρ w = mfderiv I J f 1 w := (hρ_apply w).symm
    _ = mfderiv I J (T ∘ f) 1 (-v) := hleft.symm.trans hright
    _ = T (mfderiv I J f 1 (-v)) := hmiddle
    _ = -(ρ v)ᵀ := by
      rw [hρ_apply, map_neg, map_neg]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- A faithful inverse-transpose realization of the original group gives a positive
twisted Killing form on the actual derived ideal of its tangent Lie algebra. -/
theorem posDef_derived_cartanForm_of_faithful_group
    {G E : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    (R : G →* Mˣ) (hRi : Function.Injective R) (hRc : Continuous R)
    (hRθ : ∀ g, (R (θ g) : M) = (↑((R g)⁻¹) : M)ᵀ) :
    (cartanForm (derivedLieEquiv (mulAutDifferential θ hθ hi))).toQuadraticMap.PosDef := by
  classical
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, M)
  let ϑ := mulAutDifferential θ hθ hi
  have hR : ContMDiff I J ∞ R := TauCeti.Lie.contMDiff_of_continuous_monoidHom R hRc
  let e := LieGroups.unitsLieAlgebraEquiv (A := M)
  let ρ := e.toLieHom.comp (LieGroups.homLieHom R hR)
  let : Finite R.ker := by
    rw [R.ker_eq_bot_iff.mpr hRi]
    infer_instance
  have hρ : Function.Injective ρ :=
    e.injective.comp (injective_mfderiv_of_finite_ker (I := I) (J := J) R hR)
  let : FiniteDimensional ℝ (GroupLieAlgebra I G) := by
    change FiniteDimensional ℝ E
    infer_instance
  change (cartanForm (derivedLieEquiv ϑ)).toQuadraticMap.PosDef
  apply posDef_derived_cartanForm_of_faithful_matrix ϑ ρ hρ
  exact matrixLieDifferential_neg_transpose θ hθ R hR hRθ

end GroupDifferential

section AlgebraicGroup

open _root_.AlgebraicGeometry CategoryTheory
open Scheme
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

local instance cartanPositivityOver (G : Grp (Over (Spec R))) :
    G.X.left.Over (Spec R) := ⟨G.X.hom⟩
local instance cartanPositivityGroup (G : Grp (Over (Spec R))) :
    GrpObj (G.X.left.asOver (Spec R)) := G.grp
local instance cartanPositivityTopology (G : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ G.X) :=
  realPointsTopology G.X.left

local instance cartanPositivityAlgebraicMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth (G.X.left ↘ Spec R)]

local instance cartanPositivityCharts : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (S ⟶ G.X) :=
  realPointsChartedSpace G.X.left
local instance cartanPositivityLieGroup :
    LieGroup 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞ (S ⟶ G.X) :=
  realPoints_lieGroup G.X.left

local notation "E" => (Fin (realPointsDimension G.X.left) → ℝ)
local notation "I" => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_derived_cartanForm_posDef_of_algebraicGroup_of_matrix
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    {n : ℕ} (r : (S ⟶ G.X) →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hri : Function.Injective r) (hrc : Continuous r)
    (hR : ∀ x, (r (θ x) : Matrix (Fin n) (Fin n) ℝ) = (↑((r x)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    ∃ dθ : GroupLieAlgebra I (S ⟶ G.X) ≃ₗ⁅ℝ⁆ GroupLieAlgebra I (S ⟶ G.X),
      (∀ x, dθ x = mfderiv I I θ (1 : S ⟶ G.X) x) ∧
        Function.Involutive (derivedLieEquiv dθ) ∧
        (cartanForm (derivedLieEquiv dθ)).toQuadraticMap.PosDef ∧
        HasCentralRadical ℝ (GroupLieAlgebra I (S ⟶ G.X)) := by
  let i := ϑ.hom.hom.left
  let : i.IsOver (Spec R) := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (i.asOver (Spec R)) := by
    change IsMonHom ϑ.hom.hom
    infer_instance
  have hs : ContMDiff I I ∞ θ := by
    rw [show (θ : (S ⟶ G.X) → (S ⟶ G.X)) = realPointsMap i from funext hθ]
    exact contMDiff_realPointsMap G.X.left i
  have hinv : Function.Involutive θ := by
    have hϑ' : ϑ.hom.hom ≫ ϑ.hom.hom = 𝟙 G.X :=
      congrArg (fun k : G ⟶ G ↦ k.hom.hom) hϑ
    intro x
    rw [hθ (θ x), hθ x, Category.assoc, hϑ', Category.comp_id]
  have hsi : ContMDiff I I ∞ θ.symm := by
    rw [show (θ.symm : (S ⟶ G.X) → (S ⟶ G.X)) = θ from funext (fun x ↦
      θ.injective ((θ.apply_symm_apply x).trans (hinv x).symm))]
    exact hs
  let dθ := mulAutDifferential θ hs hsi
  let : T2Space (S ⟶ G.X) := realPoints_t2Space G.X.left
  have hp : (cartanForm (derivedLieEquiv dθ)).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_group θ hs hsi r hri hrc hR
  let : FiniteDimensional ℝ (GroupLieAlgebra I (S ⟶ G.X)) := by
    change FiniteDimensional ℝ E
    infer_instance
  refine ⟨dθ, fun _ ↦ rfl, derivedLieEquiv_involutive dθ ?_, hp,
    hasCentralRadical_of_posDef_derived_cartanForm dθ hp⟩
  exact mfderiv_one_involutive θ hs hinv

set_option backward.isDefEq.respectTransparency false in
/-- The actual differential of the original algebraic Cartan involution is involutive on
the derived ideal, with positive twisted intrinsic Killing form and central ambient
solvable radical, given a faithful inverse-transpose realization. -/
theorem exists_derived_cartanForm_posDef_of_algebraicGroup
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (n : ℕ) (f : Grp.mk (Scheme.asOver G.X.left (Spec R)) ⟶
      TauCeti.GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (hR : ∀ x, (generalLinearRealPointHom G.X.left n f (θ x) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((generalLinearRealPointHom G.X.left n f x)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    ∃ dθ : GroupLieAlgebra I (S ⟶ G.X) ≃ₗ⁅ℝ⁆ GroupLieAlgebra I (S ⟶ G.X),
      (∀ x, dθ x = mfderiv I I θ (1 : S ⟶ G.X) x) ∧
        Function.Involutive (derivedLieEquiv dθ) ∧
        (cartanForm (derivedLieEquiv dθ)).toQuadraticMap.PosDef ∧
        HasCentralRadical ℝ (GroupLieAlgebra I (S ⟶ G.X)) :=
  exists_derived_cartanForm_posDef_of_algebraicGroup_of_matrix G ϑ hϑ θ hθ
    (generalLinearRealPointHom G.X.left n f)
    (injective_generalLinearRealPointHom G.X.left n f)
    (continuous_generalLinearRealPointHom G.X.left n f) hR

set_option backward.isDefEq.respectTransparency false in
/-- Compactness and separation of regular functions by the original compact
real form imply positivity of the twisted derived Killing form and centrality
of the original real Lie algebra's solvable radical. -/
theorem exists_derived_cartanForm_posDef_of_compact_realForm_of_separates
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hd : ∀ b : Γ(G.X.left, ⊤), (∀ z : points ℝ G.X.left ℂ,
      z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z →
        pointAlgHom G.X.left z b = 0) → b = 0) :
    ∃ dθ : GroupLieAlgebra I (S ⟶ G.X) ≃ₗ⁅ℝ⁆ GroupLieAlgebra I (S ⟶ G.X),
      (∀ x, dθ x = mfderiv I I θ (1 : S ⟶ G.X) x) ∧
        Function.Involutive (derivedLieEquiv dθ) ∧
        (cartanForm (derivedLieEquiv dθ)).toQuadraticMap.PosDef ∧
        HasCentralRadical ℝ (GroupLieAlgebra I (S ⟶ G.X)) := by
  let : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  obtain ⟨n, f, S₀, _, hcont, hinj, hInv⟩ :=
    exists_faithful_cartanMatrix_of_compact_realForm_of_separates G.X.left ϑ hc hd
  let r := (MulAut.conj S₀).toMonoidHom.comp (generalLinearRealPointHom G.X.left n f)
  apply exists_derived_cartanForm_posDef_of_algebraicGroup_of_matrix G ϑ hϑ θ hθ r hinj hcont
  intro x
  rw [hθ]
  exact hInv x

set_option backward.isDefEq.respectTransparency false in
/-- For a smooth geometrically connected affine real group, a Cartan involution
gives a positive twisted Killing form on the derived ideal and a central solvable radical. -/
theorem exists_derived_cartanForm_posDef_of_compact_realForm
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    ∃ dθ : GroupLieAlgebra I (S ⟶ G.X) ≃ₗ⁅ℝ⁆ GroupLieAlgebra I (S ⟶ G.X),
      (∀ x, dθ x = mfderiv I I θ (1 : S ⟶ G.X) x) ∧
        Function.Involutive (derivedLieEquiv dθ) ∧
        (cartanForm (derivedLieEquiv dθ)).toQuadraticMap.PosDef ∧
        HasCentralRadical ℝ (GroupLieAlgebra I (S ⟶ G.X)) :=
  exists_derived_cartanForm_posDef_of_compact_realForm_of_separates G ϑ hϑ θ hθ hc
    (compactRealForm_separates_of_complexification_isDomain G.X.left ϑ hϑ
      (isDomain_complexification_of_geometricallyConnected G.X.left))

end AlgebraicGroup

end Langlands.RealCoveringGroups
