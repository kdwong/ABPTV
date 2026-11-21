import LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints


/-! # Complex exponential lines in real algebraic matrix groups

Regular functions on the general linear group are holomorphic along a
complex matrix exponential line. The identity theorem therefore extends
the vanishing of a closed subgroup's equations from real parameters to
complex parameters.
-/

noncomputable section

open TauCeti
open scoped Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

private def complexMatrixExpPoint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ where
  val := NormedSpace.exp (z • A)
  inv := NormedSpace.exp (-(z • A))
  val_inv := by
    calc
      _ = NormedSpace.exp ((z • A) + -(z • A)) :=
        (NormedSpace.exp_add_of_commute (Commute.refl (z • A)).neg_right).symm
      _ = _ := by rw [add_neg_cancel, NormedSpace.exp_zero]
  inv_val := by
    calc
      _ = NormedSpace.exp (-(z • A) + (z • A)) :=
        (NormedSpace.exp_add_of_commute (Commute.refl (z • A)).neg_left).symm
      _ = _ := by rw [neg_add_cancel, NormedSpace.exp_zero]

/-- Each regular coordinate of the complex exponential of a matrix
depends holomorphically on its complex parameter. The coefficients of
the coordinate algebra may be real. -/
private theorem differentiable_generalLinearToPoint_matrixExp
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (a : GeneralLinear.coordinateHopfAlgebra ℝ n) :
    Differentiable ℂ (fun z ↦
      (GeneralLinear.generalLinearToPoint (R := ℝ) n (complexMatrixExpPoint A z)).ofConv a) := by
  let H := GeneralLinear.coordinateHopfAlgebra ℝ n
  let F (z : ℂ) : H →ₐ[ℝ] ℂ :=
    (GeneralLinear.generalLinearToPoint (R := ℝ) n (complexMatrixExpPoint A z)).ofConv
  let S : Subalgebra ℝ H :=
    { carrier := {x | Differentiable ℂ (fun z ↦ F z x)}
      mul_mem' := by
        intro x y hx hy
        change Differentiable ℂ (fun z ↦ F z (x * y))
        rw [show (fun z ↦ F z (x * y)) = (fun z ↦ F z x) * (fun z ↦ F z y) from
          funext fun z ↦ map_mul (F z) x y]
        exact (show Differentiable ℂ (fun z ↦ F z x) from hx).mul hy
      add_mem' := by
        intro x y hx hy
        change Differentiable ℂ (fun z ↦ F z (x + y))
        rw [show (fun z ↦ F z (x + y)) = (fun z ↦ F z x) + (fun z ↦ F z y) from
          funext fun z ↦ map_add (F z) x y]
        exact (show Differentiable ℂ (fun z ↦ F z x) from hx).add hy
      algebraMap_mem' := by
        intro r
        change Differentiable ℂ (fun z ↦ F z (algebraMap ℝ H r))
        simp only [AlgHom.commutes]
        exact differentiable_const _ }
  let x (i j : Fin n) : H := GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
    (GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j)))
  have hentry (B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
      Differentiable ℂ (fun z : ℂ ↦ NormedSpace.exp (z • B) i j) := by
    let p : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
    exact p.differentiable.comp (differentiable_exp_smul_const ℂ B)
  have hgen : Algebra.adjoin ℝ
      (Set.range (fun ij : Fin n × Fin n ↦ x ij.1 ij.2) ∪
        Set.range (fun ij : Fin n × Fin n ↦ HopfAlgebra.antipode ℝ (x ij.1 ij.2))) ≤ S := by
    apply Algebra.adjoin_le
    rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · change Differentiable ℂ (fun z ↦ F z (x i j))
      have h (z : ℂ) : F z (x i j) = NormedSpace.exp (z • A) i j :=
        GeneralLinear.generalLinearToPoint_apply (R := ℝ) n (complexMatrixExpPoint A z) i j
      rw [funext h]
      exact hentry A i j
    · have h (z : ℂ) : F z (HopfAlgebra.antipode ℝ (x i j)) =
          NormedSpace.exp (z • (-A)) i j := by
        change (GeneralLinear.generalLinearToPoint (R := ℝ) n (complexMatrixExpPoint A z)).ofConv
          (HopfAlgebra.antipode ℝ (x i j)) = _
        rw [← GeneralLinear.coe_inv_pointsMulEquiv_apply,
          GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_generalLinearToPoint,
          smul_neg]
        rfl
      change Differentiable ℂ (fun z ↦ F z (HopfAlgebra.antipode ℝ (x i j)))
      simp only [h]
      exact hentry (-A) i j
  rw [show _ = ⊤ from GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X ℝ n] at hgen
  exact hgen (by trivial : a ∈ (⊤ : Subalgebra ℝ H))

end Langlands.RealCoveringGroups
namespace Langlands.RealCoveringGroups

open _root_.AlgebraicGeometry CategoryTheory _root_.AlgebraicGeometry.Scheme
open Langlands.AlgebraicGeometry
open Set Filter
open scoped Topology CategoryTheory.MonObj

private theorem eq_zero_of_differentiable_ofReal {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h : ∀ t : ℝ, f t = 0) : ∀ z, f z = 0 := by
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hc : (0 : ℂ) ∈ closure ({z : ℂ | f z = (fun _ : ℂ ↦ (0 : ℂ)) z} \ {0}) := by
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨h t, by simpa using ht⟩
  intro z
  exact (AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure
    (fun x _ ↦ hf.analyticAt x) analyticOnNhd_const
    isPreconnected_univ (mem_univ (0 : ℂ)) hc) (mem_univ z)

set_option backward.isDefEq.respectTransparency false in
/-- A complex matrix exponential line lies in a closed algebraic subgroup
if its restriction to real parameters lies in that subgroup. The point
group over the complex field is taken on the original real scheme. -/
theorem exists_complexPoint_of_matrixExponential_of_real_parameters
    {n : ℕ} (G : Grp (Over (Spec (CommRingCat.of ℝ))))
    (i : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion i.hom.hom.left] (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ t : ℝ, ∃ p : specOver ℝ ℂ ⟶ G.X,
      (GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ i.hom.hom) : Matrix (Fin n) (Fin n) ℂ) =
        NormedSpace.exp ((t : ℂ) • A)) :
    ∀ z : ℂ, ∃ p : specOver ℝ ℂ ⟶ G.X,
      (GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ i.hom.hom) : Matrix (Fin n) (Fin n) ℂ) =
        NormedSpace.exp (z • A) := by
  let D := GeneralLinear.groupScheme ℝ n
  let H := GeneralLinear.coordinateHopfAlgebra ℝ n
  let v (z : ℂ) := GeneralLinear.generalLinearToPoint (R := ℝ) n (complexMatrixExpPoint A z)
  let P (z : ℂ) : specOver ℝ ℂ ⟶ D.X := GeneralLinear.groupSchemePointMulEquiv n ℂ (v z)
  have hP (z : ℂ) : GeneralLinear.schemePointsMulEquiv n ℂ (P z) = complexMatrixExpPoint A z := by
    rw [show P z = GeneralLinear.groupSchemePointMulEquiv n ℂ (v z) from rfl,
      GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv]
    exact GeneralLinear.pointToGeneralLinear_generalLinearToPoint n _
  let C := CommRingCat.of ℂ
  let k : Spec (.of H) ⟶ D.X.left := eqToHom (GeneralLinear.groupScheme_X_left ℝ n).symm
  have hEval (a : Γ(D.X.left, ⊤)) (z : ℂ) :
      (Scheme.ΓSpecIso C).hom ((P z).left.appTop a) =
        (v z).ofConv ((Scheme.ΓSpecIso (.of H)).hom (k.appTop a)) := by
    rw [show (P z).left = Spec.map (CommRingCat.ofHom (v z).ofConv) ≫ k from
      GeneralLinear.groupSchemePointMulEquiv_apply_left n ℂ (v z), Scheme.Hom.comp_appTop]
    change ((Spec.map (CommRingCat.ofHom (v z).ofConv)).appTop ≫
      (Scheme.ΓSpecIso C).hom) (k.appTop a) = _
    rw [Scheme.ΓSpecIso_naturality]
    rfl
  let : IsAffine D.X.left := by
    change IsAffine (GeneralLinear.groupScheme ℝ n).X.left
    rw [GeneralLinear.groupScheme_X_left]
    infer_instance
  obtain ⟨hG, hi⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i.hom.hom.left
  let : IsAffine G.X.left := hG
  intro z
  have hk : RingHom.ker i.hom.hom.left.appTop.hom ≤ RingHom.ker (P z).left.appTop.hom := by
    intro a ha
    change i.hom.hom.left.appTop a = 0 at ha
    change (P z).left.appTop a = 0
    apply (Scheme.ΓSpecIso C).commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    apply eq_zero_of_differentiable_ofReal
      (f := fun u ↦ (Scheme.ΓSpecIso C).hom ((P u).left.appTop a))
    · have he : (fun u ↦ (Scheme.ΓSpecIso C).hom ((P u).left.appTop a)) =
          fun u ↦ (v u).ofConv ((Scheme.ΓSpecIso (.of H)).hom (k.appTop a)) :=
        funext (hEval a)
      rw [he]
      exact differentiable_generalLinearToPoint_matrixExp n A _
    · intro t
      obtain ⟨p, hp⟩ := h t
      have he : p ≫ i.hom.hom = P (t : ℂ) := by
        apply (GeneralLinear.schemePointsMulEquiv (R := ℝ) n ℂ).injective
        apply Units.ext
        rw [hp, hP]
        rfl
      rw [← he, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ha]
      simp
  obtain ⟨p, hp⟩ := affine_factor_of_ker_le i.hom.hom.left hi (P z).left hk
  let q : specOver ℝ ℂ ⟶ G.X := Over.homMk p (by
    rw [← i.hom.hom.w, ← Category.assoc, hp]
    exact (P z).w)
  refine ⟨q, ?_⟩
  have hq : q ≫ i.hom.hom = P z := Over.OverMorphism.ext hp
  rw [hq, hP]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A real matrix exponential line contained in a closed real algebraic
group extends to a complex exponential line on its complex points.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem exists_complexPoint_of_real_matrixExponential
    {n : ℕ} (G : Grp (Over (Spec (CommRingCat.of ℝ))))
    (i : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion i.hom.hom.left] (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ t : ℝ, ∃ p : specOver ℝ ℝ ⟶ G.X,
      (GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ i.hom.hom) : Matrix (Fin n) (Fin n) ℝ) =
        NormedSpace.exp (t • A)) :
    ∀ z : ℂ, ∃ p : specOver ℝ ℂ ⟶ G.X,
      (GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ i.hom.hom) : Matrix (Fin n) (Fin n) ℂ) =
        NormedSpace.exp (z • (algebraMap ℝ ℂ).mapMatrix A) := by
  let a := Algebra.ofId ℝ ℂ
  let m := a.mapMatrix (m := Fin n)
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hm : Continuous m := (LinearMap.toContinuousLinearMap m.toLinearMap).continuous
  apply exists_complexPoint_of_matrixExponential_of_real_parameters G i
  intro t
  obtain ⟨p, hp⟩ := h t
  refine ⟨specOverHom ℝ a ≫ p, ?_⟩
  have he := congrArg Units.val
    (GeneralLinear.schemePointsMulEquiv_mapValue n ℝ a (p ≫ i.hom.hom))
  change (GeneralLinear.schemePointsMulEquiv n ℂ (specOverHom ℝ a ≫ p ≫ i.hom.hom) :
      Matrix (Fin n) (Fin n) ℂ) =
    m (GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ i.hom.hom) : Matrix (Fin n) (Fin n) ℝ) at he
  rw [Category.assoc, he, hp, NormedSpace.map_exp m hm, map_smul]
  rfl

end Langlands.RealCoveringGroups
