import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterPolynomialPowers
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootCurves
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.DualNumber

/-! # Conjugation of algebraic root curves -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "L" => specOver ℝ (Polynomial ℝ)

variable (G : Scheme) [G.Over (Spec R)] [GrpObj (G.asOver (Spec R))] [IsAffine G]

local instance rootCurveTransportPointsTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G
local instance rootCurveTransportPointsT2Space : T2Space (points ℝ G ℝ) := realPoints_t2Space G
local notation "H" => Grp.mk (G.asOver (Spec R))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [I.Boundaryless]
  [ChartedSpace F (points ℝ G ℝ)] [LieGroup I ∞ (points ℝ G ℝ)]

local instance rootCurveTransportLieGroupMinSmoothness : LieGroup I (minSmoothness ℝ 3) (points ℝ G ℝ) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)


set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by an original real group element transports the complex
points of an algebraic root curve according to its action on the tangent
vector of the real curve.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem algebraic_curve_conj_complexPoint_of_lieAdjoint_eq_smul
    (g : points ℝ G ℝ) (e e' : GroupLieAlgebra I (points ℝ G ℝ)) (c : ℝ)
    (h : LieGroups.lieAdjoint (I := I) g e = c • e')
    (u v : L ⟶ (H).X)
    (hu : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u = lieGroupExp (I := I) (t • e))
    (hv : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ v = lieGroupExp (I := I) (t • e'))
    (t : ℂ) :
    let a := specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ g
    a * (specOverHom ℝ (Polynomial.aeval t) ≫ u) * a⁻¹ =
      specOverHom ℝ (Polynomial.aeval (c • t)) ≫ v := by
  let scale := specOverHom ℝ (Polynomial.aeval (c • (Polynomial.X : Polynomial ℝ)))
  have hscale {B : Type} [CommRing B] [Algebra ℝ B] (s : B) :
      specOverHom ℝ (Polynomial.aeval s) ≫ scale =
        specOverHom ℝ (Polynomial.aeval (c • s)) := by
    have hc : (Polynomial.aeval s).comp (Polynomial.aeval (c • (Polynomial.X : Polynomial ℝ))) =
        Polynomial.aeval (c • s) := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_smul]
    apply Over.OverMorphism.ext
    change CategoryStruct.comp
        (Spec.map (CommRingCat.ofHom (Polynomial.aeval s : Polynomial ℝ →ₐ[ℝ] B).toRingHom))
        (Spec.map (CommRingCat.ofHom
          (Polynomial.aeval (c • (Polynomial.X : Polynomial ℝ))).toRingHom)) =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (c • s) : Polynomial ℝ →ₐ[ℝ] B).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun k : Polynomial ℝ →ₐ[ℝ] B ↦ Spec.map (CommRingCat.ofHom k.toRingHom)) hc
  let : IsAffine (H).X.left := inferInstanceAs (IsAffine G)
  have he : u ≫ conjugationByRealPoint G g = scale ≫ v := by
    apply affineLineHom_ext_of_realPoints
    intro s
    rw [← Category.assoc, ← Category.assoc, hscale, hu, hv,
      realPoint_comp_conjugationByRealPoint]
    have hsmooth : ContMDiff I I ∞ (MulAut.conj g : points ℝ G ℝ → points ℝ G ℝ) := by
      change ContMDiff I I ∞ (fun x : points ℝ G ℝ ↦ g * x * g⁻¹)
      exact (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    change (MulAut.conj g).toMonoidHom (lieGroupExp (I := I) (s • e)) =
      lieGroupExp (I := I) ((c • s) • e')
    rw [lieGroupExp_naturality (MulAut.conj g).toMonoidHom hsmooth]
    change lieGroupExp (I := I) (LieGroups.lieAdjoint (I := I) g (s • e)) =
      lieGroupExp (I := I) ((c • s) • e')
    rw [map_smul, h, smul_smul, smul_eq_mul, mul_comm s c]
  have hp := congrArg (fun f : L ⟶ (H).X ↦ specOverHom ℝ (Polynomial.aeval t) ≫ f) he
  rw [← Category.assoc, ← Category.assoc, hscale, comp_conjugationByRealPoint] at hp
  have hb : realBaseStructureMap (specOver ℝ ℂ) = specOverHom ℝ (Algebra.ofId ℝ ℂ) :=
    Over.OverMorphism.ext rfl
  rw [hb] at hp
  exact hp

section DualNumbers

variable [Smooth (G ↘ Spec R)]

local instance rootCurveTangentCharts :
    ChartedSpace (Fin (realPointsDimension G) → ℝ) (points ℝ G ℝ) := realPointsChartedSpace G
local notation "IG" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
local instance rootCurveTangentLieGroup : LieGroup IG ∞ (points ℝ G ℝ) := realPoints_lieGroup G
local instance rootCurveTangentMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
private theorem aeval_dualNumber_inr {B : Type} [CommRing B] [Algebra ℝ B]
    (c : B) (p : Polynomial ℝ) :
    Polynomial.aeval (TrivSqZeroExt.inr c : DualNumber B) p =
      ⟨algebraMap ℝ B (p.coeff 0), c * algebraMap ℝ B (p.coeff 1)⟩ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, hp, hq, Polynomial.coeff_add, Polynomial.coeff_add]
      apply TrivSqZeroExt.ext
      · change algebraMap ℝ B (p.coeff 0) + algebraMap ℝ B (q.coeff 0) =
          algebraMap ℝ B (p.coeff 0 + q.coeff 0)
        exact (map_add _ _ _).symm
      · change c * algebraMap ℝ B (p.coeff 1) + c * algebraMap ℝ B (q.coeff 1) =
          c * algebraMap ℝ B (p.coeff 1 + q.coeff 1)
        rw [map_add, mul_add]
  | monomial k a =>
      rw [Polynomial.aeval_monomial, TrivSqZeroExt.algebraMap_eq_inl']
      cases k with
      | zero =>
          rw [pow_zero, mul_one]
          simp [TrivSqZeroExt.inl]
      | succ k =>
          cases k with
          | zero =>
              rw [pow_one, TrivSqZeroExt.inl_mul_inr]
              simp [Polynomial.coeff_monomial, TrivSqZeroExt.inr, smul_eq_mul, mul_comm]
          | succ k =>
              have hs : (TrivSqZeroExt.inr c : DualNumber B) ^ 2 = 0 := by
                rw [pow_two, TrivSqZeroExt.inr_mul_inr]
              rw [pow_eq_zero_of_le (by omega) hs, mul_zero]
              apply TrivSqZeroExt.ext <;> simp [Polynomial.coeff_monomial]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the prescribed algebraic curve at the infinitesimal parameter
gives the scalar extension of its prescribed real tangent vector.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem algebraic_curve_eval_dualNumber_eq_realPointTangent
    (e : GroupLieAlgebra IG (points ℝ G ℝ)) (u : L ⟶ (H).X)
    (hu : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u = lieGroupExp (I := IG) (t • e))
    {B : Type} [CommRing B] [Algebra ℝ B] (c : B) :
    specOverHom ℝ (Polynomial.aeval (TrivSqZeroExt.inr c : DualNumber B)) ≫ u =
      points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ B) c)
        (realPointTangent G (1 : points ℝ G ℝ) e).val := by
  let : Algebra ℝ Γ(G, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
  apply (pointAlgHomEquiv G).injective
  change pointAlgHom G (specOverHom ℝ (Polynomial.aeval (TrivSqZeroExt.inr c : DualNumber B)) ≫ u) =
    pointAlgHom G (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ B) c)
      (realPointTangent G (1 : points ℝ G ℝ) e).val)
  apply AlgHom.ext
  intro a
  let P : Polynomial ℝ := (ΓSpecIso (.of (Polynomial ℝ))).hom (u.left.appTop a)
  have heval {A : Type} [CommRing A] [Algebra ℝ A] (t : A) :
      pointAlgHom G (specOverHom ℝ (Polynomial.aeval t) ≫ u) a = Polynomial.aeval t P := by
    change (ΓSpecIso (.of A)).hom ((specOverHom ℝ (Polynomial.aeval t) ≫ u).left.appTop a) = _
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    change ((Spec.map (CommRingCat.ofHom (Polynomial.aeval t).toRingHom)).appTop ≫
      (ΓSpecIso (.of A)).hom) (u.left.appTop a) = _
    rw [Scheme.ΓSpecIso_naturality]
    rfl
  let curve (t : ℝ) := lieGroupExp (I := IG) (t • e)
  have hcurve₀ : curve 0 = 1 := by
    change lieGroupExp (I := IG) ((0 : ℝ) • e) = 1
    rw [zero_smul, lieGroupExp_zero]
  have hreal (t : ℝ) : P.eval t = realPointsEvaluation G (curve t) a := by
    have h := heval t
    rw [hu t] at h
    exact h.symm
  have hp₀ : P.coeff 0 = pointAlgHom G (1 : points ℝ G ℝ) a := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hreal, hcurve₀]
    rfl
  have hp₁ : P.coeff 1 =
      mvfderiv IG (fun p ↦ realPointsEvaluation G p a) (1 : points ℝ G ℝ) e := by
    have hderiv : mvfderiv 𝓘(ℝ, ℝ) (fun t ↦ P.eval t) 0 (1 : ℝ) =
        mvfderiv IG (fun p ↦ realPointsEvaluation G p a) (1 : points ℝ G ℝ) e := by
      rw [show (fun t ↦ P.eval t) = (fun p ↦ realPointsEvaluation G p a) ∘ curve from funext hreal,
        mvfderiv_comp_apply_of_eq 0
          ((contMDiff_realPointsEvaluation G a).mdifferentiableAt (by simp))
          ((contMDiff_lieGroupExp_smul e).mdifferentiableAt (by simp)) hcurve₀,
        mfderiv_lieGroupExp_smul_zero]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t ↦ P.eval t) 0 (1 : ℝ) = _ at hderiv
    rw [mfderiv_eq_fderiv, (P.hasDerivAt 0).hasFDerivAt.fderiv] at hderiv
    have hcoeff : P.derivative.eval 0 = P.coeff 1 := by
      simp [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    exact hcoeff.symm.trans
      ((ContinuousLinearMap.toSpanSingleton_apply_one ℝ (P.derivative.eval 0)).symm.trans hderiv)
  rw [heval, aeval_dualNumber_inr, pointAlgHom_points_map, AlgHom.comp_apply,
    dualNumberBaseChange_apply, pointAlgHom_realTangent_coordinates, hp₀, hp₁]
  rfl

open scoped Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
private theorem dualNumberEquiv_finite_exp_inr (d : ℕ)
    (D : Matrix (Fin d) (Fin d) ℝ) (c : ℂ) :
    Matrix.dualNumberEquiv
      (IsNilpotent.exp ((TrivSqZeroExt.inr c : DualNumber ℂ) •
        D.map (algebraMap ℝ (DualNumber ℂ)))) =
      (⟨1, c • D.map (algebraMap ℝ ℂ)⟩ : DualNumber (Matrix (Fin d) (Fin d) ℂ)) := by
  let ε := (TrivSqZeroExt.inr c : DualNumber ℂ)
  let W := ε • D.map (algebraMap ℝ (DualNumber ℂ))
  have hε : ε ^ 2 = 0 := by rw [pow_two, show ε = TrivSqZeroExt.inr c from rfl, TrivSqZeroExt.inr_mul_inr]
  have hW : W ^ 2 = 0 := by
    change (ε • D.map (algebraMap ℝ (DualNumber ℂ))) ^ 2 = 0
    rw [smul_pow, hε, zero_smul]
  have hexp : IsNilpotent.exp W = 1 + W := by
    rw [IsNilpotent.exp_eq_sum hW]
    simp [Finset.sum_range_succ]
  change Matrix.dualNumberEquiv (IsNilpotent.exp W) = _
  rw [hexp, map_add, map_one]
  have hcoef : Matrix.dualNumberEquiv W =
      (TrivSqZeroExt.inr (c • D.map (algebraMap ℝ ℂ)) : DualNumber (Matrix (Fin d) (Fin d) ℂ)) := by
    apply TrivSqZeroExt.ext
    · apply Matrix.ext
      intro i j
      change ((TrivSqZeroExt.inr c : DualNumber ℂ) *
        algebraMap ℝ (DualNumber ℂ) (D i j)).fst = 0
      rw [TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.inr_mul_inl]
      rfl
    · apply Matrix.ext
      intro i j
      change ((TrivSqZeroExt.inr c : DualNumber ℂ) *
        algebraMap ℝ (DualNumber ℂ) (D i j)).snd = c * algebraMap ℝ ℂ (D i j)
      rw [TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.inr_mul_inl]
      rw [TrivSqZeroExt.snd_inr, op_smul_eq_mul]
  rw [hcoef]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.fst_mk, add_zero]
  · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.snd_mk, zero_add]

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Conjugation of two prescribed root tangent points over the complex dual
numbers implies transport of the two original algebraic root curves, with the
same scalar on the parameter.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem algebraic_curve_conj_complexPoint_of_conj_tangent
    (d : ℕ) (j : H ⟶ TauCeti.GeneralLinear.groupScheme ℝ d) [IsClosedImmersion j.hom.hom.left]
    (h k e f : GroupLieAlgebra IG (points ℝ G ℝ)) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : ⁅h, e⁆ = a • e) (hf : ⁅k, f⁆ = b • f)
    (u v : L ⟶ (H).X)
    (hu : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u = lieGroupExp (I := IG) (t • e))
    (hv : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ v = lieGroupExp (I := IG) (t • f))
    (n : points ℝ G ℂ) (c : ℂ)
    (hconj :
      MulAut.conj (points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ) n)
        (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) 1)
          (realPointTangent G (1 : points ℝ G ℝ) e).val) =
      points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) c)
        (realPointTangent G (1 : points ℝ G ℝ) f).val) (t : ℂ) :
    MulAut.conj n (specOverHom ℝ (Polynomial.aeval t) ≫ u) =
      specOverHom ℝ (Polynomial.aeval (c * t)) ≫ v := by
  let MR := Matrix (Fin d) (Fin d) ℝ
  let MC := Matrix (Fin d) (Fin d) ℂ
  let MD := Matrix (Fin d) (Fin d) (DualNumber ℂ)
  let : CompleteSpace MR := FiniteDimensional.complete ℝ MR
  let r := generalLinearRealPointHom G d j
  have hr : ContMDiff IG 𝓘(ℝ, MR) ∞ r :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom r (continuous_generalLinearRealPointHom G d j)
  let D := (LieGroups.unitsLieAlgebraEquiv (A := MR)).toLieHom.comp (LieGroups.homLieHom r hr)
  let A : MC := (D e).map (algebraMap ℝ ℂ)
  let B : MC := (D f).map (algebraMap ℝ ℂ)
  let ρ := generalLinearPointHom G d ℂ j
  let ρD := generalLinearPointHom G d (DualNumber ℂ) j
  let N := ρ n
  let inc := TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ
  let nD := points.map ℝ G inc n
  let uD := specOverHom ℝ (Polynomial.aeval (TrivSqZeroExt.inr (1 : ℂ) : DualNumber ℂ)) ≫ u
  let vD := specOverHom ℝ (Polynomial.aeval (TrivSqZeroExt.inr c : DualNumber ℂ)) ≫ v
  have huv : MulAut.conj nD uD = vD := by
    dsimp only [nD, inc, uD, vD]
    rw [algebraic_curve_eval_dualNumber_eq_realPointTangent G e u hu,
      algebraic_curve_eval_dualNumber_eq_realPointTangent G f v hv]
    exact hconj
  have hmul : nD * uD = vD * nD := by
    rw [← huv, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
  have hN :
      Matrix.dualNumberEquiv (ρD nD : MD) =
        (TrivSqZeroExt.inl (N : MC) : DualNumber MC) := by
    have hmap : ρD nD = Matrix.GeneralLinearGroup.map inc.toRingHom N := by
      change TauCeti.GeneralLinear.schemePointsMulEquiv d (DualNumber ℂ)
          ((specOverHom ℝ inc ≫ n) ≫ j.hom.hom) =
        Matrix.GeneralLinearGroup.map inc.toRingHom
          (TauCeti.GeneralLinear.schemePointsMulEquiv d ℂ (n ≫ j.hom.hom))
      rw [Category.assoc]
      exact TauCeti.GeneralLinear.schemePointsMulEquiv_mapValue d ℂ inc (n ≫ j.hom.hom)
    rw [hmap]
    rfl
  have hU :
      Matrix.dualNumberEquiv (ρD uD : MD) = (⟨1, A⟩ : DualNumber MC) := by
    have hEq : (ρD uD : MD) = IsNilpotent.exp
        ((TrivSqZeroExt.inr (1 : ℂ) : DualNumber ℂ) • (D e).map (algebraMap ℝ (DualNumber ℂ))) :=
      algebraic_curve_eq_finite_exp_of_lie_eq_smul G d j h e a ha he u hu
        (DualNumber ℂ) (TrivSqZeroExt.inr (1 : ℂ))
    rw [hEq, dualNumberEquiv_finite_exp_inr, one_smul]
  have hV :
      Matrix.dualNumberEquiv (ρD vD : MD) = (⟨1, c • B⟩ : DualNumber MC) := by
    have hEq : (ρD vD : MD) = IsNilpotent.exp
        ((TrivSqZeroExt.inr c : DualNumber ℂ) • (D f).map (algebraMap ℝ (DualNumber ℂ))) :=
      algebraic_curve_eq_finite_exp_of_lie_eq_smul G d j k f b hb hf v hv
        (DualNumber ℂ) (TrivSqZeroExt.inr c)
    rw [hEq, dualNumberEquiv_finite_exp_inr]
  have hm := congrArg ρD hmul
  rw [map_mul, map_mul] at hm
  have hm' := congrArg (fun x : MDˣ ↦ Matrix.dualNumberEquiv (x : MD)) hm
  change Matrix.dualNumberEquiv ((ρD nD : MD) * (ρD uD : MD)) =
    Matrix.dualNumberEquiv ((ρD vD : MD) * (ρD nD : MD)) at hm'
  rw [map_mul, map_mul, hN, hU, hV] at hm'
  have hAB : (N : MC) * A = (c • B) * (N : MC) := by
    have hs := congrArg TrivSqZeroExt.snd hm'
    simpa only [DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, zero_mul, mul_zero, add_zero, zero_add] using hs
  have hAB' : (N : MC) * A * (↑N⁻¹ : MC) = c • B := by
    rw [hAB, mul_assoc, Units.mul_inv, mul_one]
  have hAct : (N : MC) * (t • A) * (↑N⁻¹ : MC) = (c * t) • B := by
    rw [mul_smul_comm, smul_mul_assoc, hAB', smul_smul, mul_comm t c]
  have hD : IsNilpotent (D e) := isNilpotent_of_commutator_eq_smul ha (h := D h) (by
    change ⁅D h, D e⁆ = a • D e
    rw [← D.map_lie, he, map_smul])
  have hnil : IsNilpotent (t • A) :=
    (hD.map (RingHom.mapMatrix (algebraMap ℝ ℂ))).smul t
  have huC : (ρ (specOverHom ℝ (Polynomial.aeval t) ≫ u) : MC) = IsNilpotent.exp (t • A) :=
    algebraic_curve_eq_finite_exp_of_lie_eq_smul G d j h e a ha he u hu ℂ t
  have hvC : (ρ (specOverHom ℝ (Polynomial.aeval (c * t)) ≫ v) : MC) = IsNilpotent.exp ((c * t) • B) :=
    algebraic_curve_eq_finite_exp_of_lie_eq_smul G d j k f b hb hf v hv ℂ (c * t)
  apply injective_generalLinearPointHom G d ℂ j
  change ρ (MulAut.conj n _) = ρ _
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv]
  apply Units.ext
  change (N : MC) * (ρ (specOverHom ℝ (Polynomial.aeval t) ≫ u) : MC) * (↑N⁻¹ : MC) =
    (ρ (specOverHom ℝ (Polynomial.aeval (c * t)) ≫ v) : MC)
  rw [huC, hvC, ← hAct]
  exact (IsNilpotent.exp_smul (ConjAct.toConjAct N) hnil).symm

section SplitTorus

variable (T : Scheme) [T.Over (Spec R)] [GrpObj (T.asOver (Spec R))]
  [IsAffine T] [Smooth (T ↘ Spec R)]

local instance rootCurveTorusTopology : TopologicalSpace (points ℝ T ℝ) := realPointsTopology T
local instance rootCurveTorusCharts :
    ChartedSpace (Fin (realPointsDimension T) → ℝ) (points ℝ T ℝ) := realPointsChartedSpace T
local notation "IT" => 𝓘(ℝ, Fin (realPointsDimension T) → ℝ)
local instance rootCurveTorusLieGroup : LieGroup IT ∞ (points ℝ T ℝ) := realPoints_lieGroup T

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- A complex normalizer element sends each prescribed algebraic root curve
to the prescribed curve for the transported algebraic character. The change
of parameter is multiplication by a nonzero complex scalar.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_algebraic_curve_conj_complexPoint_of_normalizer_weight
    (i : T ⟶ G) [i.IsOver (Spec R)] [IsMonHom (i.asOver (Spec R))] [IsClosedImmersion i]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (hzero :
      let di := LieGroups.homLieHom (realPointsMap i) (contMDiff_realPointsMap T i)
      ∀ X : GroupLieAlgebra IG (points ℝ G ℝ), X ∈ di.range ↔ ∀ v, ⁅di v, X⁆ = 0)
    [LieAlgebra.HasCentralRadical ℝ (GroupLieAlgebra IG (points ℝ G ℝ))]
    (n : points ℝ G ℂ)
    (s : Grp.mk (T.asOver (Spec R)) ≅ Grp.mk (T.asOver (Spec R)))
    (hs : ∀ p : points ℝ T ℂ,
      p ≫ s.hom.hom.hom ≫ i.asOver (Spec R) = MulAut.conj n (p ≫ i.asOver (Spec R)))
    (χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
    (hχ : χ ≠ (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R))
    (e f : GroupLieAlgebra IG (points ℝ G ℝ)) (he₀ : e ≠ 0) (hf₀ : f ≠ 0)
    (he : IsAlgebraicAdjointWeight G T i χ e)
    (hf : IsAlgebraicAdjointWeight G T i (s.inv ≫ χ) f)
    (u v : L ⟶ (H).X)
    (hu : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u = lieGroupExp (I := IG) (t • e))
    (hv : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ v = lieGroupExp (I := IG) (t • f)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ t : ℂ,
      MulAut.conj n (specOverHom ℝ (Polynomial.aeval t) ≫ u) =
        specOverHom ℝ (Polynomial.aeval (c * t)) ≫ v := by
  have hperm := bijOn_algebraicAdjointRoots_of_complex_conj G T i hT n s hs
  dsimp only at hperm
  have hroot : χ ≠ (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R) ∧
      ∃ X : GroupLieAlgebra IG (points ℝ G ℝ), X ≠ 0 ∧ IsAlgebraicAdjointWeight G T i χ X :=
    ⟨hχ, e, he₀, he⟩
  have hχ' : s.inv ≫ χ ≠ (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R) :=
    (hperm.1 hroot).1
  obtain ⟨h, a, ha, hhe⟩ := exists_bracket_eq_smul_of_algebraicAdjointRoot G T i hT χ hχ e he
  obtain ⟨k, b, hb, hkf⟩ :=
    exists_bracket_eq_smul_of_algebraicAdjointRoot G T i hT (s.inv ≫ χ) hχ' f hf
  obtain ⟨c, hc, hconj⟩ :=
    exists_complex_scalar_of_complex_conj_root_tangent G T i hT hzero n s hs χ hχ e f he₀ hf₀ he hf
  obtain ⟨d, j, hj⟩ := exists_closedImmersion_generalLinear (k := ℝ) G
  let j' : H ⟶ TauCeti.GeneralLinear.groupScheme ℝ d := j
  let : IsClosedImmersion j'.hom.hom.left := hj
  exact ⟨c, hc, algebraic_curve_conj_complexPoint_of_conj_tangent G d j'
    h k e f a b ha hb hhe hkf u v hu hv n c hconj⟩

set_option backward.isDefEq.respectTransparency false in
/-- A complex point of the original split torus at which the adjoint
character takes a real value acts on the corresponding real root
exponential by multiplying its parameter by that value. -/
theorem complexTorus_conj_real_root_exponential
    (i : T ⟶ G) [i.IsOver (Spec R)] [IsMonHom (i.asOver (Spec R))]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
    (hχ : χ ≠ (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R))
    (X : GroupLieAlgebra IG (points ℝ G ℝ))
    (hX : IsAlgebraicAdjointWeight G T i χ X)
    (q : points ℝ T ℂ) (s : ℝ)
    (hs : pointAlgHom T q (Langlands.Tori.characterCoordinate R χ) = (s : ℂ))
    (t : ℝ) :
    let inc := specOverHom ℝ (Algebra.ofId ℝ ℂ)
    MulAut.conj (q ≫ i.asOver (Spec R)) (inc ≫ lieGroupExp (I := IG) (t • X)) =
      inc ≫ lieGroupExp (I := IG) ((s * t) • X) := by
  let inc := specOverHom ℝ (Algebra.ofId ℝ ℂ)
  obtain ⟨h, a, ha, hh⟩ := exists_bracket_eq_smul_of_algebraicAdjointRoot G T i hT χ hχ X hX
  obtain ⟨d, j, hj⟩ := exists_closedImmersion_generalLinear (k := ℝ) G
  let j' : H ⟶ TauCeti.GeneralLinear.groupScheme ℝ d := j
  let : IsClosedImmersion j'.hom.hom.left := hj
  obtain ⟨u, hu, _⟩ := exists_algebraic_curve_of_lie_eq_smul G (I := IG) d j' h X a ha hh
  have hweight := hX ℂ q
  dsimp only at hweight
  rw [hs] at hweight
  have hc := algebraic_curve_conj_complexPoint_of_conj_tangent G d j' h h X X a a ha ha hh hh
    u u hu hu (q ≫ i.asOver (Spec R)) (s : ℂ) hweight (t : ℂ)
  have hbase (x : ℝ) : inc ≫ lieGroupExp (I := IG) (x • X) =
      specOverHom ℝ (Polynomial.aeval (x : ℂ)) ≫ u := by
    have hpol : (Algebra.ofId ℝ ℂ).comp (Polynomial.aeval x) =
        Polynomial.aeval (x : ℂ) := by
      apply Polynomial.algHom_ext
      simp
    rw [← hu x, ← Category.assoc]
    change (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ specOverHom ℝ (Polynomial.aeval x)) ≫ u = _
    rw [specOverHom_comp_of_comp, hpol]
  change MulAut.conj (q ≫ i.asOver (Spec R)) (inc ≫ lieGroupExp (I := IG) (t • X)) =
    inc ≫ lieGroupExp (I := IG) ((s * t) • X)
  rw [hbase t, hbase (s * t)]
  simpa only [Complex.ofReal_mul] using hc



end SplitTorus

end DualNumbers

end Langlands.RealCoveringGroups
