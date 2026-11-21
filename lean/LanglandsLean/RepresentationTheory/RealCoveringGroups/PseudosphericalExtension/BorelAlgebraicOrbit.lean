import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFaithfulRealization
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexMatrixExponentialMembership
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import TauCeti.Geometry.Lie.Exponential.Trotter
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.DualNumber
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentMatrixRepresentation

/-!
# The Borel comparison in a faithful algebraic representation

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Scheme
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)

section

variable (G : Scheme) [G.Over S] [IsAlgebraicGroup G S] (n : ℕ)
    (f : Grp.mk (G.asOver S) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)

/-- The matrix representation on the complex points of an affine real
algebraic group is continuous for their original complex topology. -/
theorem continuous_generalLinearComplexPointHom :
    @Continuous _ _ (complexPointsTopology G) inferInstance
      (generalLinearPointHom G n ℂ f) := by
  let r := generalLinearPointHom G n ℂ f
  let : TopologicalSpace (points ℝ G ℂ) := complexPointsTopology G
  choose a ha using exists_evaluation_generalLinearPointHom_entry G n f
  have hEval (b : Γ(G, ⊤)) : Continuous fun z : points ℝ G ℂ ↦ pointAlgHom G z b :=
    (continuous_apply b).comp continuous_induced_dom
  have hentry (i j : Fin n) (z : points ℝ G ℂ) :
      pointAlgHom G z (a i j) = (r z : Matrix (Fin n) (Fin n) ℂ) i j :=
    ha i j ℂ z
  apply Units.continuous_iff.mpr
  refine ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ (hEval (a i j)).congr (hentry i j),
    continuous_pi fun i ↦ continuous_pi fun j ↦ ?_⟩
  let invG : G.asOver S ⟶ G.asOver S := GrpObj.inv
  apply (hEval (invG.left.appTop (a i j))).congr
  intro z
  rw [← pointAlgHom_postcomp G z invG, ← map_inv]
  exact hentry i j z⁻¹

set_option backward.isDefEq.respectTransparency false in
/-- In the faithful Cartan Gram realization the compact real form is
exactly the subgroup of complex points preserving the Gram matrix. -/
theorem compactRealForm_iff_preserves_gram [IsClosedImmersion f.hom.hom.left]
    (ϑ : Grp.mk (G.asOver S) ⟶ Grp.mk (G.asOver S))
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P)
    (hform : ∀ z : points ℝ G ℂ,
      (generalLinearPointHom G n ℂ f (z ≫ ϑ.hom.hom) : Matrix (Fin n) (Fin n) ℂ)ᵀ *
        ((algebraMap ℝ ℂ).mapMatrix P) * (generalLinearPointHom G n ℂ f z : Matrix (Fin n) (Fin n) ℂ) =
        (algebraMap ℝ ℂ).mapMatrix P)
    (z : points ℝ G ℂ) :
    z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z ↔
      (generalLinearPointHom G n ℂ f z : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        ((algebraMap ℝ ℂ).mapMatrix P) * (generalLinearPointHom G n ℂ f z : Matrix (Fin n) (Fin n) ℂ) =
        (algebraMap ℝ ℂ).mapMatrix P := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let r := generalLinearPointHom G n ℂ f
  let c := points.map ℝ G Complex.conjAe.toAlgHom
  let Q : M := (algebraMap ℝ ℂ).mapMatrix P
  have hQ : IsUnit Q := hP.map (algebraMap ℝ ℂ).mapMatrix
  choose a ha using exists_evaluation_generalLinearPointHom_entry G n f
  have hc : (r (c z) : M)ᵀ = (r z : M)ᴴ := by
    ext i j
    change (r (c z) : M) j i = star ((r z : M) j i)
    rw [← ha j i ℂ (c z), ← ha j i ℂ z]
    change pointAlgHom G (points.map ℝ G Complex.conjAe.toAlgHom z) (a j i) = _
    rw [pointAlgHom_points_map]
    rfl
  change z ≫ ϑ.hom.hom = c z ↔ (r z : M)ᴴ * Q * (r z : M) = Q
  constructor
  · intro hz
    have h := hform z
    change (r (z ≫ ϑ.hom.hom) : M)ᵀ * Q * (r z : M) = Q at h
    rwa [hz, hc] at h
  · intro hz
    apply injective_generalLinearPointHom G n ℂ f
    apply Units.ext
    apply Matrix.transpose_injective
    apply (hQ.mul (r z).isUnit).mul_right_cancel
    have h := hform z
    change (r (z ≫ ϑ.hom.hom) : M)ᵀ * Q * (r z : M) = Q at h
    change (r (z ≫ ϑ.hom.hom) : M)ᵀ * (Q * (r z : M)) =
      (r (c z) : M)ᵀ * (Q * (r z : M))
    rw [← mul_assoc, ← mul_assoc, h, hc, hz]

end


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

namespace Langlands.RealCoveringGroups

/-- If an infinitesimal generator is skew-adjoint relative to a Gram
matrix, its exponential preserves the Gram matrix. -/
theorem star_exp_mul_gram_mul_exp
    {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    [StarRing A] [ContinuousStar A] [StarModule ℚ A]
    (P X : A) (hX : star X * P + P * X = 0) :
    star (NormedSpace.exp X) * P * NormedSpace.exp X = P := by
  have h : SemiconjBy P (-X) (star X) := by
    change P * (-X) = star X * P
    rw [mul_neg]
    exact neg_eq_of_add_eq_zero_right (by simpa only [add_comm] using hX)
  have he := h.exp_right
  change P * NormedSpace.exp (-X) = NormedSpace.exp (star X) * P at he
  rw [NormedSpace.star_exp, ← he, mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel,
    NormedSpace.exp_zero, mul_one]

/-- Differentiating a Gram identity along two exponential lines gives
the corresponding identity between their infinitesimal generators. -/
theorem linear_gram_identity_of_exponential
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (T : A →L[ℝ] A) (hT : T 1 = 1) (P X Y : A)
    (h : ∀ t : ℝ, T (NormedSpace.exp (t • Y)) * P * NormedSpace.exp (t • X) = P) :
    T Y * P + P * X = 0 := by
  have he (Z : A) : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Z)) Z 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const Z (0 : ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ T (NormedSpace.exp (t • Y)) * P *
      NormedSpace.exp (t • X)) (T Y * P + P * X) 0 := by
    have hY := (T.hasFDerivAt.comp_hasDerivAt 0 (he Y)).mul_const P
    exact (hY.mul (he X)).congr_deriv (by
      simp only [Function.comp_apply, zero_smul, NormedSpace.exp_zero, hT, one_mul, mul_one])
  exact hd.unique ((hasDerivAt_const (0 : ℝ) P).congr_of_eventuallyEq
    (Filter.Eventually.of_forall h))


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme
open Langlands.AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

private theorem continuous_generalLinearToPoint
    (n : ℕ) (a : GeneralLinear.coordinateHopfAlgebra ℝ n) :
    Continuous (fun u : Matrix.GeneralLinearGroup (Fin n) ℂ ↦
      (GeneralLinear.generalLinearToPoint (R := ℝ) n u).ofConv a) := by
  let H := GeneralLinear.coordinateHopfAlgebra ℝ n
  let U := Matrix.GeneralLinearGroup (Fin n) ℂ
  let F (u : U) : H →ₐ[ℝ] ℂ :=
    (GeneralLinear.generalLinearToPoint (R := ℝ) n u).ofConv
  let S : Subalgebra ℝ H :=
    { carrier := {x | Continuous (fun u ↦ F u x)}
      mul_mem' := by
        intro x y hx hy
        change Continuous (fun u ↦ F u (x * y))
        simp only [map_mul]
        exact (show Continuous (fun u ↦ F u x) from hx).mul hy
      add_mem' := by
        intro x y hx hy
        change Continuous (fun u ↦ F u (x + y))
        simp only [map_add]
        exact (show Continuous (fun u ↦ F u x) from hx).add hy
      algebraMap_mem' := by
        intro r
        change Continuous (fun u ↦ F u (algebraMap ℝ H r))
        simp only [AlgHom.commutes]
        exact continuous_const }
  let x (i j : Fin n) : H := GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
    (GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j)))
  have hentry (i j : Fin n) : Continuous (fun u : U ↦ (↑u : Matrix (Fin n) (Fin n) ℂ) i j) :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).continuous.comp
      Units.continuous_val
  have hgen : Algebra.adjoin ℝ
      (Set.range (fun ij : Fin n × Fin n ↦ x ij.1 ij.2) ∪
        Set.range (fun ij : Fin n × Fin n ↦ HopfAlgebra.antipode ℝ (x ij.1 ij.2))) ≤ S := by
    apply Algebra.adjoin_le
    rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · change Continuous (fun u ↦ F u (x i j))
      exact (hentry i j).congr fun u ↦
        (GeneralLinear.generalLinearToPoint_apply (R := ℝ) n u i j).symm
    · have h (u : U) : F u (HopfAlgebra.antipode ℝ (x i j)) =
          (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) i j := by
        change (GeneralLinear.generalLinearToPoint (R := ℝ) n u).ofConv
          (HopfAlgebra.antipode ℝ (x i j)) = _
        rw [← GeneralLinear.coe_inv_pointsMulEquiv_apply,
          GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_generalLinearToPoint]
      change Continuous (fun u ↦ F u (HopfAlgebra.antipode ℝ (x i j)))
      exact ((hentry i j).comp continuous_inv).congr fun u ↦ (h u).symm
  rw [show _ = ⊤ from GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X ℝ n] at hgen
  exact hgen (by trivial : a ∈ (⊤ : Subalgebra ℝ H))

set_option backward.isDefEq.respectTransparency false in
/-- The complex points of a closed real matrix subgroup are closed in the
complex general linear group. -/
theorem isClosed_range_complexMatrixPoints
    {n : ℕ} (G : Grp (Over (Spec (CommRingCat.of ℝ))))
    (i : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion i.hom.hom.left] :
    IsClosed (Set.range fun p : specOver ℝ ℂ ⟶ G.X ↦
      GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ i.hom.hom)) := by
  let D := GeneralLinear.groupScheme ℝ n
  let H := GeneralLinear.coordinateHopfAlgebra ℝ n
  let U := Matrix.GeneralLinearGroup (Fin n) ℂ
  let C := CommRingCat.of ℂ
  let k : Spec (.of H) ⟶ D.X.left := eqToHom (GeneralLinear.groupScheme_X_left ℝ n).symm
  let v (u : U) := GeneralLinear.generalLinearToPoint (R := ℝ) n u
  let P (u : U) : specOver ℝ ℂ ⟶ D.X := GeneralLinear.groupSchemePointMulEquiv n ℂ (v u)
  have hP (u : U) : GeneralLinear.schemePointsMulEquiv n ℂ (P u) = u := by
    rw [show P u = GeneralLinear.groupSchemePointMulEquiv n ℂ (v u) from rfl,
      GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv]
    exact GeneralLinear.pointToGeneralLinear_generalLinearToPoint n _
  let F (a : Γ(D.X.left, ⊤)) (u : U) := (Scheme.ΓSpecIso C).hom ((P u).left.appTop a)
  have hF (a : Γ(D.X.left, ⊤)) : Continuous (F a) := by
    have he (u : U) : F a u = (v u).ofConv ((Scheme.ΓSpecIso (.of H)).hom (k.appTop a)) := by
      change (Scheme.ΓSpecIso C).hom ((P u).left.appTop a) = _
      rw [show (P u).left = Spec.map (CommRingCat.ofHom (v u).ofConv) ≫ k from
        GeneralLinear.groupSchemePointMulEquiv_apply_left n ℂ (v u), Scheme.Hom.comp_appTop]
      change ((Spec.map (CommRingCat.ofHom (v u).ofConv)).appTop ≫
        (Scheme.ΓSpecIso C).hom) (k.appTop a) = _
      rw [Scheme.ΓSpecIso_naturality]
      rfl
    exact (continuous_generalLinearToPoint n _).congr fun u ↦ (he u).symm
  let : IsAffine D.X.left := by
    change IsAffine (GeneralLinear.groupScheme ℝ n).X.left
    rw [GeneralLinear.groupScheme_X_left]
    infer_instance
  obtain ⟨hG, hi⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i.hom.hom.left
  let : IsAffine G.X.left := hG
  let J := RingHom.ker i.hom.hom.left.appTop.hom
  have hset : Set.range (fun p : specOver ℝ ℂ ⟶ G.X ↦
        GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ i.hom.hom)) =
      ⋂ a : J, {u : U | F a u = 0} := by
    ext u
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨p, hp⟩ a
      change F a u = 0
      have he : p ≫ i.hom.hom = P u :=
        (GeneralLinear.schemePointsMulEquiv n ℂ).injective (hp.trans (hP u).symm)
      have ha : i.hom.hom.left.appTop a = 0 := a.property
      unfold F
      rw [← he, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ha]
      simp
    · intro hu
      have hk : J ≤ RingHom.ker (P u).left.appTop.hom := by
        intro a ha
        change (P u).left.appTop a = 0
        apply (Scheme.ΓSpecIso C).commRingCatIsoToRingEquiv.injective
        rw [map_zero]
        exact hu ⟨a, ha⟩
      obtain ⟨p, hp⟩ := affine_factor_of_ker_le i.hom.hom.left hi (P u).left hk
      let q : specOver ℝ ℂ ⟶ G.X := Over.homMk p (by
        rw [← i.hom.hom.w, ← Category.assoc, hp]
        exact (P u).w)
      have hq : q ≫ i.hom.hom = P u := Over.OverMorphism.ext hp
      refine ⟨q, ?_⟩
      change GeneralLinear.schemePointsMulEquiv n ℂ (q ≫ i.hom.hom) = u
      rw [hq, hP]
  rw [hset]
  exact isClosed_iInter fun a ↦ isClosed_eq (hF a) continuous_const


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open Filter Manifold
open scoped ContDiff Manifold Topology

namespace Langlands.RealCoveringGroups

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
private theorem units_val_mulInvariantExp
    (X : GroupLieAlgebra 𝓘(ℝ, A) Aˣ) :
    (↑(mulInvariantExp (I := 𝓘(ℝ, A)) (G := Aˣ) X) : A) =
      NormedSpace.exp (LieGroups.unitsLieAlgebraEquiv X) := by
  let I := 𝓘(ℝ, A)
  let c (t : ℝ) := (↑(mulInvariantExp (I := I) (G := Aˣ) (t • X)) : A)
  let D := LieGroups.unitsLieAlgebraEquiv X
  have hv : MDifferentiableAt I I (Units.val : Aˣ → A) 1 :=
    Units.contMDiff_val.mdifferentiableAt (n := ∞) (by simp)
  have hd : HasDerivAt c D 0 := by
    have h := hv.hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero X
    rw [← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val] at h
    exact h
  have h₁ : c 0 = 1 := by simp [c, mulInvariantExp_zero]
  have hm (s t : ℝ) : c (s + t) = c s * c t := by
    unfold c
    rw [mulInvariantExp_add_smul, Units.val_mul]
  simpa only [c, one_smul] using oneParameter_algebra_eq_exp c D h₁ hm hd 1

/-- The Trotter product limit in a finite-dimensional real normed algebra. -/
theorem tendsto_exp_div_mul_exp_div_pow [FiniteDimensional ℝ A] (X Y : A) :
    Tendsto (fun n : ℕ ↦
      (NormedSpace.exp ((1 / (n : ℝ)) • X) *
        NormedSpace.exp ((1 / (n : ℝ)) • Y)) ^ n)
      atTop (𝓝 (NormedSpace.exp (X + Y))) := by
  let e := LieGroups.unitsLieAlgebraEquiv (A := A)
  have h := tendsto_mulInvariantExp_smul_mul_mulInvariantExp_smul_pow
    (I := 𝓘(ℝ, A)) (G := Aˣ) (e.symm X) (e.symm Y) 1
  have hv := (Units.continuous_val : Continuous (Units.val : Aˣ → A)).tendsto
    (mulInvariantExp (I := 𝓘(ℝ, A)) (G := Aˣ) ((1 : ℝ) • (e.symm X + e.symm Y)))
  have h' := hv.comp h
  simpa only [Function.comp_def, Units.val_pow_eq_pow_val, Units.val_mul, units_val_mulInvariantExp,
    one_smul, map_smul, map_add, e, LieEquiv.apply_symm_apply] using h'

/-- A closed subgroup of the group of units that contains two exponential
lines also contains the exponential line of their sum. -/
theorem exists_exp_add_mem_closedSubgroup [FiniteDimensional ℝ A]
    (H : Subgroup Aˣ) (hH : IsClosed (H : Set Aˣ)) (X Y : A)
    (hX : ∀ t : ℝ, ∃ u ∈ H, (↑u : A) = NormedSpace.exp (t • X))
    (hY : ∀ t : ℝ, ∃ u ∈ H, (↑u : A) = NormedSpace.exp (t • Y)) (t : ℝ) :
    ∃ u ∈ H, (↑u : A) = NormedSpace.exp (t • (X + Y)) := by
  classical
  choose u hu huval using hX
  choose v hv hvval using hY
  have hw : IsUnit (NormedSpace.exp (t • (X + Y))) :=
    NormedSpace.isUnit_exp_of_mem_ball (𝕂 := ℝ)
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
  obtain ⟨w, hw⟩ := hw
  let s (n : ℕ) : Aˣ := (u ((1 / (n : ℝ)) * t) * v ((1 / (n : ℝ)) * t)) ^ n
  have hs : Tendsto s atTop (𝓝 w) := by
    apply Units.isOpenEmbedding_val.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def, s, Units.val_pow_eq_pow_val, Units.val_mul, huval, hvval,
      mul_smul, ← smul_add, hw] using tendsto_exp_div_mul_exp_div_pow (t • X) (t • Y)
  exact ⟨w, hH.mem_of_tendsto hs
    (Eventually.of_forall fun n ↦ H.pow_mem (H.mul_mem (hu _) (hv _)) n), hw⟩


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Real exponential lines in a closed real algebraic matrix group give
complex exponential lines in every complex direction they span. -/
theorem exists_complexPoint_of_matrixExponential_linearCombination
    {n : ℕ} (G : Grp (Over (Spec (CommRingCat.of ℝ))))
    (i : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion i.hom.hom.left] (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t : ℝ, ∃ p : specOver ℝ ℝ ⟶ G.X,
      (GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ i.hom.hom) : Matrix (Fin n) (Fin n) ℝ) =
        NormedSpace.exp (t • A))
    (hB : ∀ t : ℝ, ∃ p : specOver ℝ ℝ ⟶ G.X,
      (GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ i.hom.hom) : Matrix (Fin n) (Fin n) ℝ) =
        NormedSpace.exp (t • B))
    (a b : ℂ) : ∃ p : specOver ℝ ℂ ⟶ G.X,
      (GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ i.hom.hom) : Matrix (Fin n) (Fin n) ℂ) =
        NormedSpace.exp (a • (algebraMap ℝ ℂ).mapMatrix A + b • (algebraMap ℝ ℂ).mapMatrix B) := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let R : (specOver ℝ ℂ ⟶ G.X) →* Mˣ :=
    (GeneralLinear.schemePointsMulEquiv (R := ℝ) n ℂ).toMonoidHom.comp
      ((yonedaGrp.map i).app (op (specOver ℝ ℂ))).hom
  have hR (p : specOver ℝ ℂ ⟶ G.X) :
      R p = GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ i.hom.hom) := rfl
  have hc : IsClosed (R.range : Set Mˣ) := isClosed_range_complexMatrixPoints G i
  let X : M := a • (algebraMap ℝ ℂ).mapMatrix A
  let Y : M := b • (algebraMap ℝ ℂ).mapMatrix B
  have hX (t : ℝ) : ∃ u ∈ R.range, (↑u : M) = NormedSpace.exp (t • X) := by
    obtain ⟨p, hp⟩ := exists_complexPoint_of_real_matrixExponential G i A hA ((t : ℂ) * a)
    refine ⟨R p, ⟨p, rfl⟩, ?_⟩
    rw [hR, hp]
    change NormedSpace.exp (((t : ℂ) * a) • (algebraMap ℝ ℂ).mapMatrix A) =
      NormedSpace.exp ((t : ℂ) • (a • (algebraMap ℝ ℂ).mapMatrix A))
    rw [mul_smul]
  have hY (t : ℝ) : ∃ u ∈ R.range, (↑u : M) = NormedSpace.exp (t • Y) := by
    obtain ⟨p, hp⟩ := exists_complexPoint_of_real_matrixExponential G i B hB ((t : ℂ) * b)
    refine ⟨R p, ⟨p, rfl⟩, ?_⟩
    rw [hR, hp]
    change NormedSpace.exp (((t : ℂ) * b) • (algebraMap ℝ ℂ).mapMatrix B) =
      NormedSpace.exp ((t : ℂ) • (b • (algebraMap ℝ ℂ).mapMatrix B))
    rw [mul_smul]
  obtain ⟨u, ⟨p, rfl⟩, hu⟩ := exists_exp_add_mem_closedSubgroup R.range hc X Y hX hY 1
  exact ⟨p, by simpa only [hR, one_smul] using hu⟩


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The exponential of the sum of a real skew-adjoint tangent and $i$
times a real self-adjoint tangent belongs to the compact real form, where
both adjoints are taken with respect to the faithful Cartan Gram matrix. -/
theorem exists_compactRealForm_matrixExponential
    (G : Scheme) [G.Over S] [IsAlgebraicGroup G S] (n : ℕ)
    (f : Grp.mk (G.asOver S) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left]
    (ϑ : Grp.mk (G.asOver S) ⟶ Grp.mk (G.asOver S))
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P)
    (hform : ∀ z : points ℝ G ℂ,
      (generalLinearPointHom G n ℂ f (z ≫ ϑ.hom.hom) : Matrix (Fin n) (Fin n) ℂ)ᵀ *
        ((algebraMap ℝ ℂ).mapMatrix P) * (generalLinearPointHom G n ℂ f z : Matrix (Fin n) (Fin n) ℂ) =
        (algebraMap ℝ ℂ).mapMatrix P)
    (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : Xᵀ * P + P * X = 0) (hY : -(Yᵀ * P) + P * Y = 0)
    (hXexp : ∀ t : ℝ, ∃ z : points ℝ G ℝ,
      (generalLinearRealPointHom G n f z : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (t • X))
    (hYexp : ∀ t : ℝ, ∃ z : points ℝ G ℝ,
      (generalLinearRealPointHom G n f z : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (t • Y))
    (t : ℝ) :
    ∃ z : points ℝ G ℂ, z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z ∧
      (generalLinearPointHom G n ℂ f z : Matrix (Fin n) (Fin n) ℂ) =
        NormedSpace.exp (t • ((algebraMap ℝ ℂ).mapMatrix X + Complex.I • (algebraMap ℝ ℂ).mapMatrix Y)) := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let φ := (algebraMap ℝ ℂ).mapMatrix (m := Fin n)
  let Xc : M := φ X
  let Yc : M := φ Y
  let Q : M := φ P
  let Z := Xc + Complex.I • Yc
  have hstar (A : Matrix (Fin n) (Fin n) ℝ) : star (φ A) = φ Aᵀ := by
    ext i j
    change star ((A j i : ℝ) : ℂ) = ((A j i : ℝ) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal]
  have hXc : star Xc * Q + Q * Xc = 0 := by
    simpa only [Xc, Q, hstar, map_add, map_mul, map_zero] using congrArg φ hX
  have hYc : -(star Yc * Q) + Q * Yc = 0 := by
    simpa only [Yc, Q, hstar, map_add, map_mul, map_neg, map_zero] using congrArg φ hY
  have hZ : star Z * Q + Q * Z = 0 := by
    dsimp only [Z]
    rw [star_add, star_smul, show star Complex.I = -Complex.I from Complex.conj_I,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      neg_smul]
    have he : star Xc * Q + -(Complex.I • (star Yc * Q)) + (Q * Xc + Complex.I • (Q * Yc)) =
        (star Xc * Q + Q * Xc) + Complex.I • (-(star Yc * Q) + Q * Yc) := by
      simp only [smul_add, smul_neg]
      abel
    rw [he, hXc, hYc, smul_zero, add_zero]
  obtain ⟨z, hz⟩ := exists_complexPoint_of_matrixExponential_linearCombination
    (Grp.mk (G.asOver S)) f X Y hXexp hYexp (t : ℂ) ((t : ℂ) * Complex.I)
  change (generalLinearPointHom G n ℂ f z : M) =
    NormedSpace.exp ((t : ℂ) • Xc + ((t : ℂ) * Complex.I) • Yc) at hz
  rw [mul_smul, ← smul_add] at hz
  have ht : star ((t : ℂ) • Z) * Q + Q * ((t : ℂ) • Z) = 0 := by
    rw [star_smul, show star (t : ℂ) = (t : ℂ) from Complex.conj_ofReal t,
      smul_mul_assoc, mul_smul_comm, ← smul_add, hZ, smul_zero]
  refine ⟨z, (compactRealForm_iff_preserves_gram G n f ϑ P hP hform z).mpr ?_, hz⟩
  change star (generalLinearPointHom G n ℂ f z : M) * Q * (generalLinearPointHom G n ℂ f z : M) = Q
  rw [hz]
  exact star_exp_mul_gram_mul_exp Q _ ht


end Langlands.RealCoveringGroups

end
end


section

namespace Langlands.RealCoveringGroups

open scoped DualNumber

variable {K I : Type*} [CommRing K] [Fintype I]

/-- The infinitesimal part of a dual-number matrix product commutes with
multiplication by constant matrices on either side. -/
theorem map_snd_mul_constant_matrices (a b : Matrix I I K) (x : Matrix I I (DualNumber K)) :
    ((a.map TrivSqZeroExt.inl) * x * (b.map TrivSqZeroExt.inl)).map TrivSqZeroExt.snd =
      a * x.map TrivSqZeroExt.snd * b := by
  have h₁ (y : Matrix I I (DualNumber K)) :
      ((a.map TrivSqZeroExt.inl) * y).map TrivSqZeroExt.snd = a * y.map TrivSqZeroExt.snd := by
    ext i j
    change (TrivSqZeroExt.sndHom K K) (∑ k, TrivSqZeroExt.inl (a i k) * y k j) =
      ∑ k, a i k * (y k j).snd
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [TrivSqZeroExt.snd_mul, smul_eq_mul]
  have h₂ (y : Matrix I I (DualNumber K)) :
      (y * (b.map TrivSqZeroExt.inl)).map TrivSqZeroExt.snd = y.map TrivSqZeroExt.snd * b := by
    ext i j
    change (TrivSqZeroExt.sndHom K K) (∑ k, y i k * TrivSqZeroExt.inl (b k j)) =
      ∑ k, (y i k).snd * b k j
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [TrivSqZeroExt.snd_mul, smul_eq_mul, mul_comm]
  rw [h₂, h₁]


end Langlands.RealCoveringGroups

end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local notation "S" => Spec (CommRingCat.of ℝ)

variable (G : Scheme) [G.Over S] [IsAlgebraicGroup G S] [IsAffine G] [Smooth (G ↘ S)]

local notation "IG" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
private local instance : TopologicalSpace (points ℝ G ℝ) := realPointsTopology G
private local instance : T2Space (points ℝ G ℝ) := realPoints_t2Space G
private local instance : ChartedSpace (Fin (realPointsDimension G) → ℝ) (points ℝ G ℝ) :=
  realPointsChartedSpace G
private local instance : LieGroup IG ∞ (points ℝ G ℝ) := realPoints_lieGroup G
private local instance (n : ℕ) : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) :=
  FiniteDimensional.complete ℝ _
private local instance : Algebra ℝ Γ(G, ⊤) :=
  AlgHomPointsPresheaf.gammaAlgebra (CommRingCat.of ℝ) (G.asOver S)

set_option backward.isDefEq.respectTransparency false in
/-- The infinitesimal matrix of a complex dual-number point based at the
identity is the sum of the real differential matrices of its two tangent
components, with the imaginary component multiplied by $i$. -/
theorem exists_matrix_parts_of_complex_dualNumber {n : ℕ}
    (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    (hf : ContMDiff IG 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ (generalLinearRealPointHom G n f))
    (q : points ℝ G (DualNumber ℂ))
    (hq : ∀ a : Γ(G, ⊤), (pointAlgHom G q a).fst =
      (pointAlgHom G (1 : points ℝ G ℝ) a : ℂ)) :
    let D := (LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin n) (Fin n) ℝ)).toLieHom.comp
      (LieGroups.homLieHom (generalLinearRealPointHom G n f) hf)
    ∃ x y : GroupLieAlgebra IG (points ℝ G ℝ),
      (generalLinearPointHom G n (DualNumber ℂ) f q).val.map TrivSqZeroExt.snd =
        (algebraMap ℝ ℂ).mapMatrix (D x) + Complex.I • (algebraMap ℝ ℂ).mapMatrix (D y) := by
  dsimp only
  obtain ⟨⟨x, y⟩, hxy, _⟩ := existsUnique_real_imaginary_tangent G q hq
  refine ⟨x, y, ?_⟩
  rw [show ((LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin n) (Fin n) ℝ)).toLieHom.comp
        (LieGroups.homLieHom (generalLinearRealPointHom G n f) hf)) x =
      (generalLinearPointHom G n (DualNumber ℝ) f
        (realPointTangent G (1 : points ℝ G ℝ) x).val).val.map TrivSqZeroExt.snd from
    generalLinear_differential_eq_dualNumber_snd G f hf x]
  rw [show ((LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin n) (Fin n) ℝ)).toLieHom.comp
        (LieGroups.homLieHom (generalLinearRealPointHom G n f) hf)) y =
      (generalLinearPointHom G n (DualNumber ℝ) f
        (realPointTangent G (1 : points ℝ G ℝ) y).val).val.map TrivSqZeroExt.snd from
    generalLinear_differential_eq_dualNumber_snd G f hf y]
  ext i j
  obtain ⟨a, ha⟩ := exists_evaluation_generalLinearPointHom_entry G n f i j
  have hentry (B : Type) [CommRing B] [Algebra ℝ B] (p : points ℝ G B) :
      pointAlgHom G p a = (generalLinearPointHom G n B f p).val i j := ha B p
  change ((generalLinearPointHom G n (DualNumber ℂ) f q).val i j).snd =
    (algebraMap ℝ ℂ) (((generalLinearPointHom G n (DualNumber ℝ) f
      (realPointTangent G (1 : points ℝ G ℝ) x).val).val i j).snd) +
    Complex.I * (algebraMap ℝ ℂ) (((generalLinearPointHom G n (DualNumber ℝ) f
      (realPointTangent G (1 : points ℝ G ℝ) y).val).val i j).snd)
  rw [← hentry, ← hentry, ← hentry, pointAlgHom_realTangent_coordinates,
    pointAlgHom_realTangent_coordinates]
  have hx := (hxy a).1
  have hy := (hxy a).2
  change (pointAlgHom G q a).snd.re = realPointTangentLieEquiv G x a at hx
  change (pointAlgHom G q a).snd.im = realPointTangentLieEquiv G y a at hy
  rw [← realPointTangentLieEquiv_apply, ← realPointTangentLieEquiv_apply, ← hx, ← hy]
  change (pointAlgHom G q a).snd =
    ((pointAlgHom G q a).snd.re : ℂ) + Complex.I * ((pointAlgHom G q a).snd.im : ℂ)
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im (pointAlgHom G q a).snd).symm


omit [IsAffine G] [Smooth (G ↘ S)] in
set_option backward.isDefEq.respectTransparency false in
private theorem generalLinearPointHom_map_value {n : ℕ}
    (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    {B C : Type} [CommRing B] [CommRing C] [Algebra ℝ B] [Algebra ℝ C]
    (a : B →ₐ[ℝ] C) (p : points ℝ G B) :
    (generalLinearPointHom G n C f (points.map ℝ G a p)).val =
      (generalLinearPointHom G n B f p).val.map a := by
  ext i j
  obtain ⟨b, hb⟩ := exists_evaluation_generalLinearPointHom_entry G n f i j
  change (generalLinearPointHom G n C f (points.map ℝ G a p)).val i j =
    a ((generalLinearPointHom G n B f p).val i j)
  calc
    _ = pointAlgHom G (points.map ℝ G a p) b := (hb C _).symm
    _ = a (pointAlgHom G p b) := by rw [pointAlgHom_points_map]; rfl
    _ = _ := congrArg a (hb B p)

private def scalarExtensionOnPoints {B C : Type} [CommRing B] [CommRing C]
    [Algebra ℝ B] [Algebra ℝ C] (a : B →ₐ[ℝ] C) :
    points ℝ G B →* points ℝ G C where
  toFun := points.map ℝ G a
  map_one' := MonObj.comp_one _
  map_mul' := points.map_is_group_hom ℝ G a

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Conjugation of a real infinitesimal matrix by an actual complex
point belongs to the complex span of the real tangent matrices. -/
theorem conjugate_realDifferential_eq_complexified {n : ℕ}
    (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    (hf : ContMDiff IG 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ (generalLinearRealPointHom G n f))
    (z : points ℝ G ℂ) (X : GroupLieAlgebra IG (points ℝ G ℝ)) :
    let D := (LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin n) (Fin n) ℝ)).toLieHom.comp
      (LieGroups.homLieHom (generalLinearRealPointHom G n f) hf)
    let R := generalLinearPointHom G n ℂ f
    ∃ x y : GroupLieAlgebra IG (points ℝ G ℝ),
      (R z).val * (algebraMap ℝ ℂ).mapMatrix (D X) * (R z⁻¹).val =
        (algebraMap ℝ ℂ).mapMatrix (D x) + Complex.I • (algebraMap ℝ ℂ).mapMatrix (D y) := by
  dsimp only
  let k := dualNumberBaseChange (Algebra.ofId ℝ ℂ) 1
  let i := TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ
  let r := TrivSqZeroExt.fstHom ℝ ℂ ℂ
  let P := (realPointTangent G (1 : points ℝ G ℝ) X).val
  let p := points.map ℝ G k P
  let u := points.map ℝ G i z
  let q := u * p * u⁻¹
  let R := generalLinearPointHom G n ℂ f
  let T := generalLinearPointHom G n (DualNumber ℂ) f
  let E := scalarExtensionOnPoints G (Algebra.ofId ℝ ℂ)
  let D := (LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin n) (Fin n) ℝ)).toLieHom.comp
    (LieGroups.homLieHom (generalLinearRealPointHom G n f) hf)
  have hp0 : points.map ℝ G r p = 1 := by
    have hbase : points.map ℝ G r p = points.map ℝ G (Algebra.ofId ℝ ℂ)
        (1 : points ℝ G ℝ) := by
      apply (pointAlgHomEquiv G).injective
      apply AlgHom.ext
      intro a
      change pointAlgHom G (points.map ℝ G r p) a =
        pointAlgHom G (points.map ℝ G (Algebra.ofId ℝ ℂ) (1 : points ℝ G ℝ)) a
      simp only [p, pointAlgHom_points_map, AlgHom.comp_apply]
      change r (k (pointAlgHom G P a)) = (pointAlgHom G (1 : points ℝ G ℝ) a : ℂ)
      rw [show P = (realPointTangent G (1 : points ℝ G ℝ) X).val from rfl,
        pointAlgHom_realTangent_coordinates]
      dsimp only [k]
      rw [dualNumberBaseChange_apply]
      rfl
    exact hbase.trans E.map_one
  let F : points ℝ G (DualNumber ℂ) →* points ℝ G ℂ := scalarExtensionOnPoints G r
  have hq0 : F q = 1 := by
    change F (u * p * u⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show F p = 1 from hp0, mul_one, mul_inv_cancel]
  have hq (a : Γ(G, ⊤)) : (pointAlgHom G q a).fst =
      (pointAlgHom G (1 : points ℝ G ℝ) a : ℂ) := by
    have he : (pointAlgHom G q a).fst = pointAlgHom G (F q) a := by
      change _ = pointAlgHom G (points.map ℝ G r q) a
      rw [pointAlgHom_points_map]
      rfl
    rw [he, hq0, ← E.map_one]
    change pointAlgHom G (points.map ℝ G (Algebra.ofId ℝ ℂ) 1) a = _
    rw [pointAlgHom_points_map]
    rfl
  obtain ⟨x, y, hxy⟩ := exists_matrix_parts_of_complex_dualNumber G f hf q hq
  refine ⟨x, y, ?_⟩
  change _ = (algebraMap ℝ ℂ).mapMatrix (D x) + Complex.I • (algebraMap ℝ ℂ).mapMatrix (D y)
  rw [← hxy]
  have hu : (T u).val = (R z).val.map TrivSqZeroExt.inl := by
    exact generalLinearPointHom_map_value G f i z
  have hui : (T u⁻¹).val = (R z⁻¹).val.map TrivSqZeroExt.inl := by
    change (T ((scalarExtensionOnPoints G i z)⁻¹)).val = _
    rw [← map_inv]
    exact generalLinearPointHom_map_value G f i z⁻¹
  have hps : (T p).val.map TrivSqZeroExt.snd = (algebraMap ℝ ℂ).mapMatrix (D X) := by
    have hp := generalLinearPointHom_map_value G f k P
    change (T p).val = (generalLinearPointHom G n (DualNumber ℝ) f P).val.map k at hp
    rw [hp, show D X = (generalLinearPointHom G n (DualNumber ℝ) f P).val.map TrivSqZeroExt.snd from
      generalLinear_differential_eq_dualNumber_snd G f hf X]
    ext j l
    change (k _).snd = _
    simp [k, dualNumberBaseChange_apply]
  change _ = (T (u * p * u⁻¹)).val.map TrivSqZeroExt.snd
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hu, hui, map_snd_mul_constant_matrices, hps]


end Langlands.RealCoveringGroups

end
end

