import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.AlgebraicGroups.RootData.DerivedCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealMatrixRestrictionDeterminant
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LieGroups.ConnectedSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelStableSplitTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupClosure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealSubgroupClosureCentralizer

/-! # Algebraic subgroups of derived ideals in the presence of a split Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori LieGroups Matrix
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

attribute [local instance] RealGroupPoints.over RealGroupPoints.groupObject RealGroupPoints.topology
  RealGroupPoints.smooth RealGroupPoints.charts RealGroupPoints.lieGroup RealGroupPoints.hausdorff


attribute [local instance] LieRing.ofAssociativeRing

local instance splitIdealClosureMatrixComplete (n : ℕ) : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) :=
  FiniteDimensional.complete ℝ _

local instance splitIdealClosureMatrixUnitsChartedSpace (n : ℕ) :
    ChartedSpace (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  Units.instChartedSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4300000 in
/-- Regular determinants of restricted representations separate each
nonzero central tangent vector contained in the differential image of
a split torus, while vanishing on the connected derived subgroup.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_regularFunction_vanishing_derived_of_central_mem_splitTorus
    (G A : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom]
    (hA : IsSplitTorus ℝ A) (j : A ⟶ G) (Z : Tangent G)
    (hZ : Z ∈ LieAlgebra.center ℝ (Tangent G))
    (hZ0 : Z ≠ 0) (z : Tangent A)
    (hz : homLieDifferential (I := Chart A) (J := Chart G)
      (show RP A →* RP G from ((yonedaGrp.map j).app (op S)).hom) z = Z) :
    ∃ b : Γ(G.X.left, ⊤),
      (∀ x ∈ lieSubalgebraSubgroup
          (LieAlgebra.derivedSeries ℝ (Tangent G) 1).toLieSubalgebra,
        realPointsEvaluation G.X.left x b = 0) ∧
      mvfderiv (Chart G) (fun x : RP G ↦ realPointsEvaluation G.X.left x b) 1 Z ≠ 0 := by
  let : IsAffineHom (G.X.left ↘ Spec R) := isAffineHom_of_isAffine _
  let : IsAlgebraicGroup G.X.left (Spec R) := inferInstance
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let : T2Space (points ℝ G.X.left ℝ) := realPoints_t2Space G.X.left
  obtain ⟨n, f₀, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let f : G ⟶ TauCeti.GeneralLinear.groupScheme ℝ n := f₀
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let r : RP G →* Mˣ := generalLinearRealPointHom G.X.left n f
  let : ChartedSpace M Mˣ := splitIdealClosureMatrixUnitsChartedSpace n
  have hr : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ r :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom r
      (continuous_generalLinearRealPointHom G.X.left n f)
  have hf' : IsClosedImmersion f.hom.hom.left := hf
  have hri : Function.Injective r :=
    @injective_generalLinearRealPointHom G.X.left _ _ n f hf'
  let : Finite r.ker := by rw [r.ker_eq_bot_iff.mpr hri]; infer_instance
  let d := (unitsLieAlgebraEquiv (A := M)).toLieHom.comp (homLieHom r hr)
  have hdi : Function.Injective d :=
    (unitsLieAlgebraEquiv (A := M)).injective.comp (injective_mfderiv_of_finite_ker r hr)
  let q := realGroupHom j
  have hq : ContMDiff (Chart A) (Chart G) ∞ q := realGroupHom_smooth j
  let rA : RP A →* Mˣ := generalLinearRealPointHom A.X.left n (j ≫ f)
  have hrAcomp : rA = r.comp q := by
    apply MonoidHom.ext
    intro x
    change TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ (x ≫ (j ≫ f).hom.hom) =
      TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ ((x ≫ j.hom.hom) ≫ f.hom.hom)
    rw [Grp.comp_hom_hom, Category.assoc]
  have hrA : ContMDiff (Chart A) 𝓘(ℝ, M) ∞ rA := by
    rw [hrAcomp]
    exact hr.comp hq
  let a := homLieDifferential (I := Chart A) (J := 𝓘(ℝ, M)) rA z
  have ha : unitsLieAlgebraEquiv (A := M) a = d Z := by
    change unitsLieAlgebraEquiv (A := M)
      (homLieDifferential (I := Chart A) (J := 𝓘(ℝ, M)) rA z) = d Z
    rw [hrAcomp, homLieDifferential_comp q r hq hr, ContinuousLinearMap.comp_apply]
    change homLieDifferential (I := Chart A) (J := Chart G) q z = Z at hz
    rw [hz] <;> rfl
  obtain ⟨e, w, he⟩ := exists_real_eigenbasis_of_splitTorus_matrix_differential A hA (j ≫ f) hrA z
  have hdZ : d Z ≠ 0 := fun h ↦ hZ0 (hdi (h.trans d.map_zero.symm))
  have he' (i : Fin n) : d Z *ᵥ e i = w i • e i := by
    rw [← ha]
    exact he i
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! hn
    apply hdZ
    apply Matrix.toLin'.injective
    apply e.ext
    intro i
    rw [map_zero]
    change d Z *ᵥ e i = 0
    rw [he' i, hn i, zero_smul]
  obtain ⟨P, hP, hcomm, hsep⟩ :=
    exists_commuting_eigenprojector_trace_ne_zero (d Z) e w he' i hi
  have hD (X : Tangent G) : Commute P (d X) :=
    hcomm _ (sub_eq_zero.mp (show ⁅d Z, d X⁆ = 0 by
      rw [← d.map_lie, ← lie_skew Z X,
        (LieModule.mem_maxTrivSubmodule ℝ (Tangent G) (Tangent G) Z).mp hZ X, neg_zero, map_zero]))
  let Q : M := 1 - P
  let F : M →L[ℝ] M := (LinearMap.mulLeft ℝ P).toContinuousLinearMap
  let tr := (Matrix.traceLinearMap (Fin n) ℝ ℝ).comp (F.toLinearMap.comp d.toLinearMap)
  have htr : (LieAlgebra.derivedSeries ℝ (Tangent G) 1).toSubmodule ≤ tr.ker := by
    change (LieAlgebra.derivedSeries ℝ (Tangent G) 1).toLieSubalgebra.toSubmodule ≤ tr.ker
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨X, Y, rfl⟩
    change (P * d ⁅X, Y⁆).trace = 0
    rw [d.map_lie]
    change (P * (d X * d Y - d Y * d X)).trace = 0
    rw [mul_sub, Matrix.trace_sub, sub_eq_zero]
    calc
      _ = (d Y * (P * d X)).trace := by
        rw [← mul_assoc, Matrix.trace_mul_comm (P * d X) (d Y)]
      _ = _ := by rw [← mul_assoc, ← (hD Y).eq, mul_assoc]
  let C : Subgroup (RP G) :=
    { carrier := {x | Commute P (r x : M)}
      one_mem' := by simp only [Set.mem_ofPred_eq, map_one, Units.val_one]; exact Commute.one_right P
      mul_mem' := by
        intro x y hx hy
        change Commute P (r (x * y) : M)
        rw [map_mul, Units.val_mul]
        exact hx.mul_right hy
      inv_mem' := by
        intro x hx
        change Commute P (r (x⁻¹) : M)
        rw [map_inv]
        exact Commute.units_inv_right hx }
  let φ : C →* M :=
    { toFun := fun x ↦ Q + P * (r (x : RP G) : M)
      map_one' := by
        change (1 - P) + P * (r 1 : M) = 1
        rw [map_one, Units.val_one, mul_one, sub_add_cancel]
      map_mul' := by
        intro x y
        let A : M := r (x : RP G)
        let B : M := r (y : RP G)
        change Q + P * (r ((x : RP G) * (y : RP G)) : M) = (Q + P * A) * (Q + P * B)
        rw [map_mul, Units.val_mul]
        change Q + P * (A * B) = _
        have hc : Commute P A := x.property
        have hq : Commute A Q := (Commute.one_right A).sub_right hc.symm
        have hQQ : Q * Q = Q := hP.one_sub.eq
        have hQP : Q * P = 0 := hP.one_sub_mul_self
        have hPAQ : (P * A) * Q = 0 := by
          rw [mul_assoc, hq.eq, ← mul_assoc, show P * Q = 0 from hP.mul_one_sub_self, zero_mul]
        have hPAP : (P * A) * P = P * A := by rw [mul_assoc, ← hc.eq, ← mul_assoc, hP.eq]
        simp only [add_mul, mul_add, ← mul_assoc, hQQ, hQP, hPAQ, hPAP, zero_add, add_zero] }
  let χ := Matrix.detMonoidHom.comp φ
  obtain ⟨b, hb⟩ := exists_evaluation_affine_matrix_det_sub_one G.X.left f Q P
  have hbC (x : C) : realPointsEvaluation G.X.left (x : RP G) b = χ x - 1 := hb (x : RP G)
  have hexp (X : Tangent G) (t : ℝ) :
      (r (lieGroupExp (I := Chart G) (t • X)) : M) = NormedSpace.exp (t • d X) := by
    rw [lieGroupExp_naturality r hr, units_val_lieGroupExp]
    change NormedSpace.exp (d (t • X)) = _
    rw [map_smul]
  let c (X : Tangent G) (t : ℝ) : C := ⟨lieGroupExp (I := Chart G) (t • X), by
    change Commute P (r (lieGroupExp (I := Chart G) (t • X)) : M)
    rw [hexp]
    exact ((hD X).smul_right t).exp_right⟩
  have hc0 (X : Tangent G) : c X 0 = 1 := by
    apply Subtype.ext
    exact (congrArg (lieGroupExp (I := Chart G)) (zero_smul ℝ X)).trans lieGroupExp_zero
  have hc_add (X : Tangent G) (s t : ℝ) : c X (s + t) = c X s * c X t :=
    Subtype.ext (lieGroupExp_smul_add X s t)
  have hderiv (X : Tangent G) : HasDerivAt (fun t ↦ χ (c X t)) (tr X) 0 := by
    have hm : HasDerivAt (fun t : ℝ ↦ (r (c X t : RP G) : M)) (d X) 0 := by
      simpa only [c, hexp, zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const (d X) (0 : ℝ)
    apply hasDerivAt_realMatrix_det_of_one (fun t ↦ Q + F (r (c X t : RP G) : M))
    · rw [hc0]
      change (1 - P) + P * (r 1 : M) = 1
      rw [map_one, Units.val_one, mul_one, sub_add_cancel]
    · exact (hasDerivAt_const_add_iff Q).mpr (F.hasFDerivAt.comp_hasDerivAt 0 hm)
  have hdχ (X : Tangent G) (hX : X ∈ LieAlgebra.derivedSeries ℝ (Tangent G) 1) :
      χ (c X 1) = 1 := by
    apply Complex.ofReal_injective
    have hz : tr X = 0 := htr hX
    simpa only [hz, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Complex.ofReal_one] using
      oneParameter_complex_eq_exp_of_hasDerivAt_zero
        (fun t ↦ ((χ (c X t) : ℝ) : ℂ)) (tr X) (by simp [hc0])
        (fun s t ↦ by rw [hc_add, map_mul, Complex.ofReal_mul])
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv X)) 1
  have hsub : lieSubalgebraSubgroup
      (LieAlgebra.derivedSeries ℝ (Tangent G) 1).toLieSubalgebra ≤ χ.ker.map C.subtype := by
    apply (lieSubalgebraSubgroup_le_iff _ _).mpr
    intro X hX
    refine ⟨c X 1, MonoidHom.mem_ker.mpr (hdχ X hX), ?_⟩
    change lieGroupExp (I := Chart G) (1 • X) = lieExp X
    rw [one_smul, lieGroupExp_eq_lieExp]
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hsub hx
    exact (hbC y).trans (sub_eq_zero.mpr (MonoidHom.mem_ker.mp hy))
  · let curve : ℝ → RP G := fun t ↦ lieGroupExp (I := Chart G) (t • Z)
    let v (x : RP G) := realPointsEvaluation G.X.left x b
    have hd : HasDerivAt (v ∘ curve) (tr Z) 0 := by
      rw [show v ∘ curve = (fun t ↦ χ (c Z t) - 1) from funext fun t ↦ hbC (c Z t)]
      exact (hderiv Z).sub_const 1
    have hv : ContMDiff (Chart G) 𝓘(ℝ, ℝ) ∞ v := contMDiff_realPointsEvaluation G.X.left b
    have hc := (contMDiff_lieGroupExp_smul Z).mdifferentiableAt (by simp) (x := (0 : ℝ))
    have hchain := mvfderiv_comp_apply_of_eq (0 : ℝ)
      (hv.mdifferentiableAt (by simp) (x := (1 : RP G))) hc
      (show curve 0 = 1 by simp [curve, lieGroupExp_zero]) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (v ∘ curve) 0 (1 : ℝ) = _ at hchain
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv,
      show mfderiv 𝓘(ℝ, ℝ) (Chart G) curve 0 (1 : ℝ) = Z from mfderiv_lieGroupExp_smul_zero Z] at hchain
    exact fun hz ↦ hsep ((ContinuousLinearMap.toSpanSingleton_apply_one ℝ (tr Z)).symm.trans (hchain.trans hz))

end Langlands.RealCoveringGroups
