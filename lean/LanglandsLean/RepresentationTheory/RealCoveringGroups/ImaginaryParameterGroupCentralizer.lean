import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneTorusReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LieGroups.SubgroupTangent
import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# The group centralizer of the imaginary part of a parameter

The centralizer is taken in the original group. Its ambient curve tangent
set is computed in a faithful smooth linear realization.
-/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance imaginaryParameterGroupCentralizerMinSmoothness :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

local instance imaginaryParameterGroupCentralizerTangentFiniteDimensional :
    FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
/-- The centralizer of a one-parameter subgroup is the stabilizer of its
generator under the adjoint action.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem mem_centralizer_exp_line_iff (Z : GroupLieAlgebra I G) (g : G) :
    g ∈ Subgroup.centralizer (Set.range (fun t : ℝ ↦ lieGroupExp (I := I) (t • Z))) ↔
      LieGroups.lieAdjoint (I := I) g Z = Z := by
  have hconj (t : ℝ) : (MulAut.conj g) (lieGroupExp (I := I) (t • Z)) =
      lieGroupExp (I := I) (t • LieGroups.lieAdjoint (I := I) g Z) := by
    change (MulAut.conj g).toMonoidHom (lieGroupExp (I := I) (t • Z)) = _
    rw [lieGroupExp_naturality (MulAut.conj g).toMonoidHom
      (LieGroups.contMDiff_conjugation (I := I) g)]
    change lieGroupExp (I := I) (LieGroups.lieAdjoint (I := I) g (t • Z)) = _
    rw [map_smul]
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    have he : (fun t : ℝ ↦ lieGroupExp (I := I) (t • LieGroups.lieAdjoint (I := I) g Z)) =
        fun t : ℝ ↦ lieGroupExp (I := I) (t • Z) := by
      funext t
      rw [← hconj t, MulAut.conj_apply, ← h _ ⟨t, rfl⟩, mul_inv_cancel_right]
    have hd := congrArg (fun c : ℝ → G ↦
      (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) : E)) he
    exact (mfderiv_lieGroupExp_smul_zero (LieGroups.lieAdjoint (I := I) g Z)).symm.trans
      (hd.trans (mfderiv_lieGroupExp_smul_zero Z))
  · rintro h _ ⟨t, rfl⟩
    have ht := hconj t
    rw [h, MulAut.conj_apply] at ht
    exact (mul_inv_eq_iff_eq_mul.mp ht).symm

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
/-- In a faithful smooth linear realization, the ambient tangent set of the
centralizer of the exponential line is the Lie centralizer of its generator.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem subgroupTangentSet_centralizer_exp_line
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (Z : GroupLieAlgebra I G) :
    LieGroups.subgroupTangentSet (I := I)
        (Subgroup.centralizer (Set.range (fun t : ℝ ↦ lieGroupExp (I := I) (t • Z)))) =
      {X | ⁅Z, X⁆ = 0} := by
  let J := 𝓘(ℝ, A)
  let d := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  let : Finite ρ.ker := Finite.of_injective (fun _ : ρ.ker ↦ PUnit.unit)
    (fun x y _ ↦ Subtype.ext
      (hρi ((MonoidHom.mem_ker.mp x.property).trans (MonoidHom.mem_ker.mp y.property).symm)))
  have hdi : Function.Injective d :=
    (LieGroups.unitsLieAlgebraEquiv (A := A)).injective.comp
      (injective_mfderiv_of_finite_ker ρ hρ)
  ext X
  constructor
  · rintro ⟨γ, hγ0, hγ, hγs, hγd⟩
    change mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X at hγd
    have hv : ContMDiff J J ∞ (Units.val : Aˣ → A) := Units.contMDiff_val
    have hcurve := mfderiv_comp_apply_of_eq (0 : ℝ)
      ((hv.comp hρ).mdifferentiableAt (x := (1 : G)) (by simp)) hγs hγ0 (1 : ℝ)
    rw [hγd] at hcurve
    have hlinear := mfderiv_comp_apply_of_eq (1 : G)
      (hv.mdifferentiableAt (x := (1 : Aˣ)) (by simp)) (hρ.mdifferentiableAt (by simp))
      (ρ.map_one) X
    have hval : mfderiv J J (Units.val : Aˣ → A) (1 : Aˣ) (mfderiv I J ρ 1 X) = d X := by
      rw [← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val]
      rfl
    have hs := (mdifferentiableAt_iff_differentiableAt.mp
      ((hv.comp hρ).mdifferentiableAt (x := γ 0) (by simp) |>.comp 0 hγs)).hasFDerivAt.hasDerivAt
    rw [← mfderiv_eq_fderiv] at hs
    have hderiv : @Eq A (mfderiv 𝓘(ℝ, ℝ) J ((Units.val ∘ ρ) ∘ γ) 0 (1 : ℝ)) (d X) :=
      hcurve.trans (hlinear.trans hval)
    change HasDerivAt (fun t : ℝ ↦ (ρ (γ t) : A))
      (mfderiv 𝓘(ℝ, ℝ) J ((Units.val ∘ ρ) ∘ γ) 0 (1 : ℝ)) 0 at hs
    have hd : HasDerivAt (fun t : ℝ ↦ (ρ (γ t) : A)) (d X) 0 := hderiv ▸ hs
    have heq : (fun t : ℝ ↦ (ρ (γ t) : A) * d Z) = fun t ↦ d Z * (ρ (γ t) : A) := by
      funext t
      have hfix := (mem_centralizer_exp_line_iff Z (γ t)).mp (hγ t)
      have ha := LieGroups.homLieDifferential_adjoint ρ hρ (γ t) Z
      rw [hfix] at ha
      have ha' := congrArg (LieGroups.unitsLieAlgebraEquiv (A := A)) ha
      rw [unitsLieAlgebraEquiv_lieAdjoint] at ha'
      change d Z = (ρ (γ t) : A) * d Z * (↑((ρ (γ t))⁻¹) : A) at ha'
      calc
        _ = ((ρ (γ t) : A) * d Z * (↑((ρ (γ t))⁻¹) : A)) * (ρ (γ t) : A) := by
          rw [mul_assoc, Units.inv_mul, mul_one]
        _ = _ := by rw [← ha']
    have hl := hd.mul_const (d Z)
    rw [heq] at hl
    have hb := hl.unique (hd.const_mul (d Z))
    change ⁅Z, X⁆ = 0
    apply hdi
    rw [d.map_lie, map_zero]
    exact sub_eq_zero.mpr hb.symm
  · intro h
    change ⁅Z, X⁆ = 0 at h
    refine ⟨fun s : ℝ ↦ lieGroupExp (I := I) (s • X), by simp [lieGroupExp_zero], ?_,
      (contMDiff_lieGroupExp_smul X).mdifferentiableAt (by simp),
      mfderiv_lieGroupExp_smul_zero X⟩
    intro s
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨t, rfl⟩
    exact commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hρi _ _ (by
      rw [smul_lie, lie_smul, h, smul_zero, smul_zero])

variable [IsKilling ℝ (GroupLieAlgebra I G)]
  (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra I G)]

/-- The group centralizer of the exponential line of the Killing-form dual
of the imaginary parameter.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
def imaginaryParameterGroupCentralizer (ν : a →ₗ[ℝ] ℂ) : Subgroup G :=
  Subgroup.centralizer (Set.range (fun t : ℝ ↦
    lieGroupExp (I := I) (t • (imaginaryParameterElement a ν : GroupLieAlgebra I G))))

omit [IsTriangularizable ℝ a (GroupLieAlgebra I G)] in
/-- Its ambient tangent set is the Lie centralizer calculated from the
vanishing coroots.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem subgroupTangentSet_imaginaryParameterGroupCentralizer
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (ν : a →ₗ[ℝ] ℂ) :
    LieGroups.subgroupTangentSet (I := I) (imaginaryParameterGroupCentralizer a ν) =
      (imaginaryParameterCentralizer a ν : Set (GroupLieAlgebra I G)) :=
  subgroupTangentSet_centralizer_exp_line ρ hρ hρi _

section RealPoints

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory
open _root_.Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

variable (X : Scheme) [X.Over (Spec (.of ℝ))]
  [IsAlgebraicGroup X (Spec (.of ℝ))] [Smooth (X ↘ Spec (.of ℝ))]

local instance imaginaryParameterGroupCentralizerRealPointsAffine : IsAffine X :=
  isAffine_of_isAffineHom (X ↘ Spec (.of ℝ))
local instance imaginaryParameterGroupCentralizerRealPointsTopology :
    TopologicalSpace (points ℝ X ℝ) := realPointsTopology X
local instance imaginaryParameterGroupCentralizerRealPointsT2 : T2Space (points ℝ X ℝ) :=
  realPoints_t2Space X
local instance imaginaryParameterGroupCentralizerRealPointsCharts :
    ChartedSpace (Fin (realPointsDimension X) → ℝ) (points ℝ X ℝ) :=
  realPointsChartedSpace X

local notation "Chart" => 𝓘(ℝ, Fin (realPointsDimension X) → ℝ)
local notation "Tangent" => GroupLieAlgebra Chart (points ℝ X ℝ)

local instance imaginaryParameterGroupCentralizerRealPointsLieGroup :
    LieGroup Chart ∞ (points ℝ X ℝ) := realPoints_lieGroup X
local instance imaginaryParameterGroupCentralizerRealPointsTangentFiniteDimensional :
    FiniteDimensional ℝ Tangent :=
  inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension X) → ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- On the original real points of a smooth affine algebraic group with
semisimple split Lie algebra, the tangent calculation uses the faithful
matrix representation furnished by the algebraic group.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem subgroupTangentSet_imaginaryParameterGroupCentralizer_realPoints
    [IsKilling ℝ Tangent] (b : LieSubalgebra ℝ Tangent) [b.IsCartanSubalgebra]
    (ν : b →ₗ[ℝ] ℂ) :
    LieGroups.subgroupTangentSet (I := Chart) (imaginaryParameterGroupCentralizer b ν) =
      (imaginaryParameterCentralizer b ν : Set Tangent) := by
  obtain ⟨n, r, hi, hc⟩ := exists_faithful_continuous_matrixRepresentation X
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : points ℝ X ℝ →* Mˣ := r
  have hs : ContMDiff Chart 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hc
  exact subgroupTangentSet_imaginaryParameterGroupCentralizer b ρ hs hi ν

end RealPoints

end Langlands.RealCoveringGroups
