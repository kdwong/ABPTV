import LanglandsLean.AlgebraicGeometry.AlgHomPointsPresheaf
import LanglandsLean.AlgebraicGeometry.RealPoints
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Local charts on real points

The local construction uses the implicit function theorem for the equations of a standard
étale presentation. The real-point carrier and topology are the ones in `RealPoints`.

## Knowledge base

The home entry is `unitary_shimura.real_points_lie_structure`.
-/

noncomputable section

open Set Filter
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry
open scoped Topology ContDiff CategoryTheory.MonObj Polynomial

namespace Langlands.RealCoveringGroups

/-- Near a solution where the last partial derivative is invertible, projection onto the
first coordinate gives a chart of the level set with an analytic inverse in ambient coordinates.
The open set `W` permits an additional nonvanishing condition on the level set. -/
private theorem exists_implicitChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E × ℝ → ℝ} {u : E × ℝ} {W : Set (E × ℝ)} {c : ℝ}
    (hu : f u = c) (hW : IsOpen W) (huW : u ∈ W) (hf : ContDiffAt ℝ ω f u)
    (hd : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible) :
    ∃ e : OpenPartialHomeomorph {p : E × ℝ // f p = c ∧ p ∈ W} E,
      ⟨u, hu, huW⟩ ∈ e.source ∧
      (∀ p, e p = p.val.1) ∧
      AnalyticOnNhd ℝ (fun x ↦ (e.symm x).val) e.target := by
  subst c
  classical
  let ψ := hf.implicitFunction (by simp) hd
  have hsol : ∀ᶠ x in 𝓝 u.1, f (x, ψ x) = f u :=
    hf.eventually_apply_implicitFunction (by simp) hd
  have huniq : ∀ᶠ p in 𝓝 u, f p = f u ↔ ψ p.1 = p.2 :=
    hf.eventually_apply_eq_iff_implicitFunction (by simp) hd
  have han : AnalyticAt ℝ ψ u.1 :=
    (hf.contDiffAt_implicitFunction (by simp) hd).analyticAt
  obtain ⟨U, hU, hUopen, huU⟩ := mem_nhds_iff.mp (hsol.and han.eventually_analyticAt)
  obtain ⟨V, hV, hVopen, huV⟩ := mem_nhds_iff.mp huniq
  let graph (x : E) := (x, ψ x)
  have hgraph : AnalyticOnNhd ℝ graph U :=
    fun x hx ↦ analyticAt_id.prod ((hU hx).2)
  let target := U ∩ graph ⁻¹' (V ∩ W)
  have htarget : IsOpen target :=
    hgraph.continuousOn.isOpen_inter_preimage hUopen (hVopen.inter hW)
  let X := {p : E × ℝ // f p = f u ∧ p ∈ W}
  let source : Set X := {p | p.val ∈ V ∧ p.val.1 ∈ U}
  have hsource : IsOpen source :=
    (hVopen.preimage continuous_subtype_val).inter
      (hUopen.preimage (continuous_fst.comp continuous_subtype_val))
  have hgraph_eq (p : X) (hp : p ∈ source) : graph p.val.1 = p.val :=
    Prod.ext rfl ((hV hp.1).mp p.property.1)
  have hg (x : E) (hx : x ∈ target) : f (graph x) = f u ∧ graph x ∈ W :=
    ⟨(hU hx.1).1, hx.2.2⟩
  let inv (x : E) : X := if hx : x ∈ target then ⟨graph x, hg x hx⟩ else ⟨u, rfl, huW⟩
  have hinv (x : E) (hx : x ∈ target) : (inv x).val = graph x := by simp [inv, hx]
  let e : OpenPartialHomeomorph X E :=
    { toFun := fun p ↦ p.val.1
      invFun := inv
      source := source
      target := target
      map_source' := by
        intro p hp
        exact ⟨hp.2, by rw [mem_preimage, hgraph_eq p hp]; exact ⟨hp.1, p.property.2⟩⟩
      map_target' := by
        intro x hx
        change (inv x).val ∈ V ∧ (inv x).val.1 ∈ U
        rw [hinv x hx]
        exact ⟨hx.2.1, hx.1⟩
      left_inv' := by
        intro p hp
        have hx : p.val.1 ∈ target := ⟨hp.2, by
          rw [mem_preimage, hgraph_eq p hp]; exact ⟨hp.1, p.property.2⟩⟩
        exact Subtype.ext ((hinv p.val.1 hx).trans (hgraph_eq p hp))
      right_inv' := fun x hx ↦ congrArg Prod.fst (hinv x hx)
      continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        exact (hgraph.continuousOn.mono inter_subset_left).congr (fun x hx ↦ hinv x hx)
      open_source := hsource
      open_target := htarget }
  refine ⟨e, ⟨huV, huU⟩, fun _ ↦ rfl, ?_⟩
  intro x hx
  exact (hgraph x hx.1).congr (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨target, htarget.mem_nhds hx, fun x hx ↦ (hinv x hx).symm⟩)

section AffineCoordinates

variable (G : Scheme) [G.Over (Spec (.of ℝ))]
  [GrpObj (Scheme.asOver G (Spec (.of ℝ)))]

local instance : Algebra ℝ Γ(G, ⊤) :=
  AlgHomPointsPresheaf.gammaAlgebra (.of ℝ) (Scheme.asOver G (Spec (.of ℝ)))

/-- Evaluation of the original point as a homomorphism of real algebras. -/
def pointAlgHom {R : Type} [CommRing R] [Algebra ℝ R] (p : points ℝ G R) :
    Γ(G, ⊤) →ₐ[ℝ] R where
  toRingHom := (p.left.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
  commutes' r := by
    let p' : Spec (.of R) ⟶ G := p.left
    let base : CommRingCat.of ℝ ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap ℝ R)
    have hp : p' ≫ (G ↘ Spec (.of ℝ)) = Spec.map base := Over.w p
    have hΓ : (G ↘ Spec (.of ℝ)).appTop ≫ p'.appTop = (Spec.map base).appTop := by
      rw [← Scheme.Hom.comp_appTop, hp]
    change (((Scheme.ΓSpecIso (.of ℝ)).inv ≫ (G ↘ Spec (.of ℝ)).appTop) ≫
      (p'.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom)) r = base r
    rw [Category.assoc, ← Category.assoc (f := (G ↘ Spec (.of ℝ)).appTop), hΓ]
    rw [Scheme.ΓSpecIso_naturality]
    simp

private def realPointAlgHom (p : points ℝ G ℝ) : Γ(G, ⊤) →ₐ[ℝ] ℝ := pointAlgHom G p

/-- The affine correspondence between the original points and evaluations. -/
def pointAlgHomEquiv {R : Type} [CommRing R] [Algebra ℝ R] [IsAffine G] :
    points ℝ G R ≃ (Γ(G, ⊤) →ₐ[ℝ] R) :=
  Equiv.ofBijective (pointAlgHom G) ⟨by
    intro p q h
    apply Over.OverMorphism.ext
    apply AlgebraicGeometry.ext_of_isAffine (Y := G)
    ext a
    exact (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.injective
      (congrArg (fun χ : Γ(G, ⊤) →ₐ[ℝ] R ↦ χ a) h), by
    intro χ
    let χ' : Γ(G, ⊤) ⟶ CommRingCat.of R := CommRingCat.ofHom χ.toRingHom
    let p : points ℝ G R := Over.homMk (Spec.map χ' ≫ G.isoSpec.inv) (by
      change (Spec.map χ' ≫ G.isoSpec.inv) ≫ (G ↘ Spec (.of ℝ)) = _
      rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv,
        ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext r
      exact χ.commutes r)
    refine ⟨p, AlgHom.ext fun a ↦ ?_⟩
    change ((G.isoSpec.inv.appTop ≫ (Spec.map χ').appTop) ≫
      (Scheme.ΓSpecIso (.of R)).hom) a = χ' a
    rw [Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc]
    have hi : G.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(G, ⊤)).hom = 𝟙 _ := by
      rw [← G.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop, G.toSpecΓ_isoSpec_inv]
      simp
    rw [hi, Category.id_comp]⟩

private def realPointAlgHomEquiv [IsAffine G] : points ℝ G ℝ ≃ (Γ(G, ⊤) →ₐ[ℝ] ℝ) :=
  pointAlgHomEquiv G

/-- Evaluation is compatible with change of the algebra of points. -/
theorem pointAlgHom_points_map {R R' : Type} [CommRing R] [CommRing R']
    [Algebra ℝ R] [Algebra ℝ R'] (f : R →ₐ[ℝ] R') (p : points ℝ G R) :
    pointAlgHom G (points.map ℝ G f p) = f.comp (pointAlgHom G p) := by
  let p' : Spec (.of R) ⟶ G := p.left
  let f' : CommRingCat.of R ⟶ CommRingCat.of R' := CommRingCat.ofHom f.toRingHom
  ext a
  change (((Spec.map f' ≫ p').appTop ≫ (Scheme.ΓSpecIso (.of R')).hom) a) =
    ((p'.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ f') a
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc]

/-- Evaluation after a morphism is evaluation of the pulled-back regular function. -/
theorem pointAlgHom_postcomp {R : Type} [CommRing R] [Algebra ℝ R]
    {H : Scheme} [H.Over (Spec (.of ℝ))] [GrpObj (Scheme.asOver H (Spec (.of ℝ)))]
    (p : points ℝ G R) (f : Scheme.asOver G (Spec (.of ℝ)) ⟶ Scheme.asOver H (Spec (.of ℝ)))
    (a : Γ(H, ⊤)) : pointAlgHom H (p ≫ f) a = pointAlgHom G p (f.left.appTop a) := by
  change ((p.left ≫ f.left).appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) a = _
  rw [Scheme.Hom.comp_appTop]
  rfl

end AffineCoordinates

section StandardEtale

variable {n : ℕ}

private def etaleEval (p : (MvPolynomial (Fin n) ℝ)[X]) (z : (Fin n → ℝ) × ℝ) : ℝ :=
  (p.map (MvPolynomial.eval z.1)).eval z.2

private theorem analyticAt_mvPolynomial_eval (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    AnalyticAt ℝ (fun y ↦ MvPolynomial.eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (analyticAt_const (v := a) (x := x))
  | add p q hp hq =>
      have he : (fun y ↦ MvPolynomial.eval y (p + q)) =
          (fun y ↦ MvPolynomial.eval y p) + (fun y ↦ MvPolynomial.eval y q) := by
        funext y
        exact map_add (MvPolynomial.eval y) p q
      rw [he]
      exact hp.add hq
  | mul_X p i hp =>
      let l := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
      have he : (fun y ↦ MvPolynomial.eval y (p * MvPolynomial.X i)) =
          (fun y ↦ MvPolynomial.eval y p) * (l : (Fin n → ℝ) → ℝ) := by
        funext y
        simp [l]
      rw [he]
      exact hp.mul (l.analyticAt x)

private theorem analyticAt_etaleEval (p : (MvPolynomial (Fin n) ℝ)[X])
    (z : (Fin n → ℝ) × ℝ) : AnalyticAt ℝ (etaleEval p) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      have he : etaleEval (p + q) = etaleEval p + etaleEval q := by
        funext w
        simp [etaleEval]
      rw [he]
      exact hp.add hq
  | monomial m a =>
      have he : etaleEval (Polynomial.monomial m a) =
          (fun w : (Fin n → ℝ) × ℝ ↦ MvPolynomial.eval w.1 a) * (fun w ↦ w.2) ^ m := by
        funext w
        simp [etaleEval, mul_comm]
      rw [he]
      exact ((analyticAt_mvPolynomial_eval a z.1).comp
        ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).analyticAt z)).mul
        (((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).analyticAt z).pow m)

private theorem isInvertible_etaleEval_partial (p : (MvPolynomial (Fin n) ℝ)[X])
    (u : (Fin n → ℝ) × ℝ) (h : etaleEval p.derivative u ≠ 0) :
    (fderiv ℝ (etaleEval p) u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ).IsInvertible := by
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h)
  suffices (fderiv ℝ (etaleEval p) u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ) =
      (e : ℝ →L[ℝ] ℝ) by
    rw [this]
    exact ContinuousLinearMap.isInvertible_equiv
  have hf := (analyticAt_etaleEval p u).differentiableAt.hasFDerivAt
  have hcurve : HasFDerivAt (fun y : ℝ ↦ (u.1, y))
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ) u.2 := by
    exact (hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2)
  have hpartial := hf.comp u.2 hcurve
  have hpoly := ((p.map (MvPolynomial.eval u.1)).hasFDerivAt u.2)
  have he : HasFDerivAt (fun y : ℝ ↦ etaleEval p (u.1, y)) (e : ℝ →L[ℝ] ℝ) u.2 := by
    have hmap : (e : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((p.map (MvPolynomial.eval u.1)).derivative.eval u.2) := by
      ext
      simp [e, etaleEval, Polynomial.derivative_map]
    rw [hmap]
    exact hpoly
  exact hpartial.unique he

variable {S : Type*} [CommRing S] [Algebra ℝ S] [Algebra (MvPolynomial (Fin n) ℝ) S]
  [IsScalarTower ℝ (MvPolynomial (Fin n) ℝ) S]
  (P : StandardEtalePresentation (MvPolynomial (Fin n) ℝ) S)

private def etaleCoordinates (χ : S →ₐ[ℝ] ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i ↦ χ (algebraMap (MvPolynomial (Fin n) ℝ) S (MvPolynomial.X i)), χ P.x)

private theorem etaleEval_etaleCoordinates (χ : S →ₐ[ℝ] ℝ) (p : (MvPolynomial (Fin n) ℝ)[X]) :
    etaleEval p (etaleCoordinates P χ) = χ (Polynomial.aeval P.x p) := by
  have h : (MvPolynomial.eval (etaleCoordinates P χ).1 : MvPolynomial (Fin n) ℝ →+* ℝ) =
      χ.toRingHom.comp (algebraMap (MvPolynomial (Fin n) ℝ) S) := by
    exact congrArg AlgHom.toRingHom (MvPolynomial.aeval_unique
      (χ.comp (IsScalarTower.toAlgHom ℝ (MvPolynomial (Fin n) ℝ) S))).symm
  rw [etaleEval, ← Polynomial.eval₂_eq_eval_map, h, Polynomial.aeval_def]
  exact (Polynomial.hom_eval₂ p (algebraMap (MvPolynomial (Fin n) ℝ) S) χ.toRingHom P.x).symm

private theorem etaleCoordinates_eq_zero (χ : S →ₐ[ℝ] ℝ) :
    etaleEval P.f (etaleCoordinates P χ) = 0 := by
  rw [etaleEval_etaleCoordinates, P.hasMap.1, map_zero]

private theorem etaleCoordinates_ne_zero (χ : S →ₐ[ℝ] ℝ) :
    etaleEval P.g (etaleCoordinates P χ) ≠ 0 := by
  rw [etaleEval_etaleCoordinates]
  exact (P.hasMap.2.map χ.toRingHom).ne_zero

private theorem etaleCoordinates_derivative_ne_zero (χ : S →ₐ[ℝ] ℝ) :
    etaleEval P.f.derivative (etaleCoordinates P χ) ≠ 0 := by
  rw [etaleEval_etaleCoordinates]
  exact (P.hasMap.isUnit_derivative_f.map χ.toRingHom).ne_zero

/-- Every evaluation of the presented algebra is a quotient of evaluations of polynomials
in the presentation coordinates, with a nonvanishing denominator. -/
private theorem exists_etaleEval_div (a : S) :
    ∃ (p : (MvPolynomial (Fin n) ℝ)[X]) (m : ℕ), ∀ χ : S →ₐ[ℝ] ℝ,
      χ a = etaleEval p (etaleCoordinates P χ) / etaleEval P.g (etaleCoordinates P χ) ^ m := by
  obtain ⟨p, m, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
  refine ⟨p, m, fun χ ↦ (eq_div_iff (pow_ne_zero _ (etaleCoordinates_ne_zero P χ))).mpr ?_⟩
  simpa only [etaleEval_etaleCoordinates, map_mul, map_pow] using congrArg χ hp

/-- The point of the presented algebra obtained from a root of its defining equation. -/
private def etalePoint (z : (Fin n → ℝ) × ℝ) (hf : etaleEval P.f z = 0)
    (hg : etaleEval P.g z ≠ 0) : S →ₐ[ℝ] ℝ := by
  letI : Algebra (MvPolynomial (Fin n) ℝ) ℝ := (MvPolynomial.eval z.1).toAlgebra
  letI : IsScalarTower ℝ (MvPolynomial (Fin n) ℝ) ℝ :=
    IsScalarTower.of_algebraMap_eq (fun r ↦ by
      change r = MvPolynomial.eval z.1 (MvPolynomial.C r)
      rw [MvPolynomial.eval_C])
  have hz : P.P.HasMap z.2 := by
    simpa only [StandardEtalePair.HasMap, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      isUnit_iff_ne_zero, RingHom.algebraMap_toAlgebra, etaleEval] using And.intro hf hg
  exact ((P.P.lift z.2 hz).comp P.equivRing.toAlgHom).restrictScalars ℝ

private theorem etaleCoordinates_etalePoint (z : (Fin n → ℝ) × ℝ) (hf : etaleEval P.f z = 0)
    (hg : etaleEval P.g z ≠ 0) : etaleCoordinates P (etalePoint P z hf hg) = z := by
  classical
  apply Prod.ext
  · funext i
    simp [etaleCoordinates, etalePoint, RingHom.algebraMap_toAlgebra, MvPolynomial.eval_X]
  · simp [etaleCoordinates, etalePoint]

private theorem etaleCoordinates_injective : Function.Injective (etaleCoordinates P) := by
  intro χ χ' h
  ext a
  obtain ⟨p, m, hp⟩ := exists_etaleEval_div P a
  rw [hp χ, hp χ', h]

include P in
private theorem eq_zero_of_forall_realAlgHom_of_standardEtale [IsDomain S]
    (χ₀ : S →ₐ[ℝ] ℝ) (s : S) (U : Set ((Fin n → ℝ) × ℝ)) (hU : IsOpen U)
    (hχ₀ : etaleCoordinates P χ₀ ∈ U)
    (hs : ∀ χ : S →ₐ[ℝ] ℝ, etaleCoordinates P χ ∈ U → χ s = 0) : s = 0 := by
  let R := MvPolynomial (Fin n) ℝ
  let W : Set ((Fin n → ℝ) × ℝ) := {z | etaleEval P.g z ≠ 0} ∩ U
  have hW : IsOpen W := (isOpen_ne_fun
    (continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_etaleEval P.g z).continuousAt)
    continuous_const).inter hU
  let u := etaleCoordinates P χ₀
  have huW : u ∈ W := ⟨etaleCoordinates_ne_zero P χ₀, hχ₀⟩
  obtain ⟨e, hu, he, _⟩ := exists_implicitChart
    (etaleCoordinates_eq_zero P χ₀) hW huW
    (analyticAt_etaleEval P.f u).contDiffAt
    (isInvertible_etaleEval_partial P.f u (etaleCoordinates_derivative_ne_zero P χ₀))
  let x₀ := e ⟨u, etaleCoordinates_eq_zero P χ₀, huW⟩
  have hpoly (p : R)
      (hp : ∀ χ : S →ₐ[ℝ] ℝ, etaleCoordinates P χ ∈ U → χ (algebraMap R S p) = 0) :
      p = 0 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp e.open_target x₀ (e.map_source hu)
    rw [ball_pi x₀ hδ] at hball
    apply MvPolynomial.funext_set (fun i ↦ Metric.ball (x₀ i) δ)
    · intro i
      rw [Real.ball_eq_Ioo]
      exact Set.Ioo_infinite (by linarith)
    · intro x hx
      let z := e.symm x
      let χ := etalePoint P z.val z.property.1 z.property.2.1
      have hcoord' : etaleCoordinates P χ = z.val :=
        etaleCoordinates_etalePoint P z.val z.property.1 z.property.2.1
      have hx' : x ∈ e.target := hball hx
      have hcoord : (etaleCoordinates P χ).1 = x := by
        rw [hcoord']
        exact (he z).symm.trans (e.right_inv hx')
      have hχ : χ.toRingHom.comp (algebraMap R S) = MvPolynomial.eval x := by
        rw [← hcoord]
        exact congrArg AlgHom.toRingHom (MvPolynomial.aeval_unique
          (χ.comp (IsScalarTower.toAlgHom ℝ R S)))
      rw [map_zero, ← hχ]
      exact hp χ (hcoord'.symm ▸ z.property.2.2)
  obtain ⟨p, m, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
  have hx : IsIntegral R P.x := ⟨P.f, P.monic_f, P.hasMap.1⟩
  have hpint : IsIntegral R (Polynomial.aeval P.x p) :=
    (adjoin_le_integralClosure hx) (Polynomial.aeval_mem_adjoin_singleton R P.x)
  have hz : Polynomial.aeval P.x p = 0 := by
    by_contra hne
    obtain ⟨r, hr, t, ht⟩ := hpint.isAlgebraic.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hne)
    apply hr (hpoly r fun χ hχ ↦ ?_)
    simp only [ht, ← hp, map_mul, hs χ hχ, zero_mul]
  exact (mul_eq_zero.mp (hp.trans hz)).resolve_right
    (pow_ne_zero _ P.hasMap.2.ne_zero)

end StandardEtale

/-- The real points of a smooth integral real affine algebra with a real point
separate its elements. -/
theorem eq_zero_of_forall_realAlgHom_of_smooth
    {A : Type*} [CommRing A] [IsDomain A] [Algebra ℝ A] [Algebra.Smooth ℝ A]
    (χ₀ : A →ₐ[ℝ] ℝ) (a : A) (ha : ∀ χ : A →ₐ[ℝ] ℝ, χ a = 0) : a = 0 := by
  let q := RingHom.ker χ₀.toRingHom
  let : q.IsPrime := RingHom.ker_isPrime χ₀.toRingHom
  let : Algebra.IsSmoothAt ℝ q := by
    change (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus ℝ A
    rw [Algebra.smoothLocus_eq_univ]
    trivial
  obtain ⟨b, hb, n, hAlg, hTower, hEtale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := ℝ) (p := q)
  let _ := hAlg
  let _ := hTower
  let _ := hEtale
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation
    (R := MvPolynomial (Fin n) ℝ) (S := Localization.Away b)
  have hbχ : χ₀ b ≠ 0 := hb
  have hb0 : b ≠ 0 := fun h ↦ hbχ (h.symm ▸ χ₀.map_zero)
  let : IsDomain (Localization.Away b) := IsLocalization.Away.isDomain _ hb0
  let χ₁ : Localization.Away b →ₐ[ℝ] ℝ :=
    IsLocalization.Away.liftAlgHom b (f := χ₀) (isUnit_iff_ne_zero.mpr hbχ)
  have hinj := IsLocalization.injective (Localization.Away b)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hb0)
  apply hinj
  rw [map_zero]
  exact eq_zero_of_forall_realAlgHom_of_standardEtale P χ₁ _ univ isOpen_univ trivial fun χ _ ↦
    ha (χ.comp (IsScalarTower.toAlgHom ℝ A (Localization.Away b)))

section RealPointCharts

variable (G : Scheme) [G.Over (Spec (.of ℝ))]
  [GrpObj (Scheme.asOver G (Spec (.of ℝ)))] [IsAffine G]

local instance : Algebra ℝ Γ(G, ⊤) :=
  AlgHomPointsPresheaf.gammaAlgebra (.of ℝ) (Scheme.asOver G (Spec (.of ℝ)))

local instance : TopologicalSpace (points ℝ G ℝ) := realPointsTopology G

omit [GrpObj (Scheme.asOver G (Spec (.of ℝ)))] in
/-- The coordinate algebra of a smooth affine real scheme is smooth over the reals. -/
theorem smooth_coordinateAlgebra [Smooth (G ↘ Spec (.of ℝ))] :
    Algebra.Smooth ℝ Γ(G, ⊤) := by
  have h : G.isoSpec.inv ≫ (G ↘ Spec (.of ℝ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℝ Γ(G, ⊤))) := by
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have hs : Smooth (G.isoSpec.inv ≫ (G ↘ Spec (.of ℝ))) :=
    HasRingHomProperty.comp_of_isOpenImmersion (P := @Smooth) _ _ inferInstance
  rw [h] at hs
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)

variable {n : ℕ} (b : Γ(G, ⊤))
  [Algebra (MvPolynomial (Fin n) ℝ) (Localization.Away b)]
  [IsScalarTower ℝ (MvPolynomial (Fin n) ℝ) (Localization.Away b)]
  (P : StandardEtalePresentation (MvPolynomial (Fin n) ℝ) (Localization.Away b))

private def localizedRealPoint (p : points ℝ G ℝ) (hp : realPointsEvaluation G p b ≠ 0) :
    Localization.Away b →ₐ[ℝ] ℝ :=
  IsLocalization.Away.liftAlgHom b (f := realPointAlgHom G p) (isUnit_iff_ne_zero.mpr hp)

omit [IsAffine G] in
private theorem localizedRealPoint_algebraMap (p : points ℝ G ℝ)
    (hp : realPointsEvaluation G p b ≠ 0) (a : Γ(G, ⊤)) :
    localizedRealPoint G b p hp (algebraMap Γ(G, ⊤) (Localization.Away b) a) =
      realPointsEvaluation G p a :=
  IsLocalization.Away.lift_eq b (isUnit_iff_ne_zero.mpr hp) a

omit [IsAffine G] in
private theorem exists_localizedRealPoint_div (c : Localization.Away b) :
    ∃ (a : Γ(G, ⊤)) (m : ℕ), ∀ p (hp : realPointsEvaluation G p b ≠ 0),
      localizedRealPoint G b p hp c =
        realPointsEvaluation G p a / realPointsEvaluation G p b ^ m := by
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj b c
  refine ⟨a, m, fun p hp ↦ (eq_div_iff (pow_ne_zero _ hp)).mpr ?_⟩
  simpa only [map_mul, map_pow, localizedRealPoint_algebraMap] using
    congrArg (localizedRealPoint G b p hp) ha

private theorem formallyUnramified_dualNumber_ext
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FormallyUnramified R A]
    (φ ψ : A →+* DualNumber ℝ)
    (hR : ∀ r, φ (algebraMap R A r) = ψ (algebraMap R A r))
    (hred : ∀ a, (φ a).fst = (ψ a).fst) : φ = ψ := by
  let : Algebra R (DualNumber ℝ) := (φ.comp (algebraMap R A)).toAlgebra
  let f : A →ₐ[R] DualNumber ℝ := { φ with commutes' := fun _ ↦ rfl }
  let g : A →ₐ[R] DualNumber ℝ := { ψ with commutes' := fun r ↦ (hR r).symm }
  let J := RingHom.ker (TrivSqZeroExt.fstHom ℝ ℝ ℝ).toRingHom
  have hJ : J ^ 2 = ⊥ := by
    rw [pow_two]
    apply le_antisymm (Ideal.mul_le.mpr ?_) bot_le
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    change x * y = 0
    apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, hx, hy]
  have h : f = g := by
    apply Algebra.FormallyUnramified.comp_injective J hJ
    ext a
    change Ideal.Quotient.mk J (φ a) = Ideal.Quotient.mk J (ψ a)
    rw [Ideal.Quotient.eq]
    change (φ a - ψ a).fst = 0
    rw [TrivSqZeroExt.fst_sub, hred, sub_self]
  exact congrArg AlgHom.toRingHom h

omit [IsAffine G] [GrpObj (Scheme.asOver G (Spec (.of ℝ)))] in
private theorem dualNumber_ext_of_localized_coordinates
    [Algebra.FormallyUnramified (MvPolynomial (Fin n) ℝ) (Localization.Away b)]
    (a : Fin n → Γ(G, ⊤)) (m : Fin n → ℕ)
    (hfrac : ∀ i, algebraMap (MvPolynomial (Fin n) ℝ) (Localization.Away b) (MvPolynomial.X i) *
      algebraMap Γ(G, ⊤) (Localization.Away b) b ^ m i =
        algebraMap Γ(G, ⊤) (Localization.Away b) (a i))
    (φ ψ : Γ(G, ⊤) →ₐ[ℝ] DualNumber ℝ) (u : Fin n → DualNumber ℝ)
    (hred : ∀ c, (φ c).fst = (ψ c).fst) (hφ : (φ b).fst ≠ 0)
    (hφu : ∀ i, φ (a i) = u i * φ b ^ m i) (hψu : ∀ i, ψ (a i) = u i * ψ b ^ m i) :
    φ = ψ := by
  have hφb : IsUnit (φ b) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hφ)
  have hψb : IsUnit (ψ b) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (hred b ▸ hφ))
  let f : Localization.Away b →ₐ[ℝ] DualNumber ℝ :=
    IsLocalization.Away.liftAlgHom b (f := φ) hφb
  let g : Localization.Away b →ₐ[ℝ] DualNumber ℝ :=
    IsLocalization.Away.liftAlgHom b (f := ψ) hψb
  have hf (c : Γ(G, ⊤)) : f (algebraMap Γ(G, ⊤) (Localization.Away b) c) = φ c :=
    IsLocalization.Away.lift_eq b hφb c
  have hg (c : Γ(G, ⊤)) : g (algebraMap Γ(G, ⊤) (Localization.Away b) c) = ψ c :=
    IsLocalization.Away.lift_eq b hψb c
  let π := TrivSqZeroExt.fstHom ℝ ℝ ℝ
  have hfg : π.comp f = π.comp g := by
    apply IsLocalization.algHom_ext (Submonoid.powers b)
    ext c
    change (f (algebraMap _ _ c)).fst = (g (algebraMap _ _ c)).fst
    rw [hf, hg]
    exact hred c
  let base := IsScalarTower.toAlgHom ℝ (MvPolynomial (Fin n) ℝ) (Localization.Away b)
  have hpoly : f.comp base = g.comp base := by
    apply MvPolynomial.algHom_ext
    intro i
    change f (algebraMap (MvPolynomial (Fin n) ℝ) _ (MvPolynomial.X i)) =
      g (algebraMap (MvPolynomial (Fin n) ℝ) _ (MvPolynomial.X i))
    have h₁ := congrArg f (hfrac i)
    have h₂ := congrArg g (hfrac i)
    simp only [map_mul, map_pow, hf, hφu] at h₁
    simp only [map_mul, map_pow, hg, hψu] at h₂
    exact ((hφb.pow _).mul_right_cancel h₁).trans ((hψb.pow _).mul_right_cancel h₂).symm
  have h := formallyUnramified_dualNumber_ext (R := MvPolynomial (Fin n) ℝ)
    f.toRingHom g.toRingHom (fun r ↦ DFunLike.congr_fun hpoly r)
    (fun c ↦ DFunLike.congr_fun hfg c)
  apply AlgHom.ext
  intro c
  exact (hf c).symm.trans ((DFunLike.congr_fun h _).trans (hg c))

include P in
private theorem exists_realPointChart_of_standardEtale (p : points ℝ G ℝ)
    (hp : realPointsEvaluation G p b ≠ 0) :
    ∃ (e : OpenPartialHomeomorph (points ℝ G ℝ) (Fin n → ℝ))
      (a : Fin n → Γ(G, ⊤)) (m : Fin n → ℕ),
      p ∈ e.source ∧ (∀ q ∈ e.source, realPointsEvaluation G q b ≠ 0) ∧
      (∀ i, EqOn (fun q ↦ e q i)
        (fun q ↦ realPointsEvaluation G q (a i) / realPointsEvaluation G q b ^ m i) e.source) ∧
      (∀ c : Γ(G, ⊤), AnalyticOnNhd ℝ (fun x ↦ realPointsEvaluation G (e.symm x) c) e.target) ∧
      ∀ (φ ψ : Γ(G, ⊤) →ₐ[ℝ] DualNumber ℝ) (u : Fin n → DualNumber ℝ),
        (∀ c, (φ c).fst = (ψ c).fst) → (φ b).fst ≠ 0 →
        (∀ i, φ (a i) = u i * φ b ^ m i) → (∀ i, ψ (a i) = u i * ψ b ^ m i) → φ = ψ := by
  classical
  let U : Set (points ℝ G ℝ) := {q | realPointsEvaluation G q b ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (continuous_realPointsEvaluation G b) continuous_const
  let W : Set ((Fin n → ℝ) × ℝ) := {z | etaleEval P.g z ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun
    (continuous_iff_continuousAt.mpr (fun z ↦ (analyticAt_etaleEval P.g z).continuousAt))
    continuous_const
  let Z := {z : (Fin n → ℝ) × ℝ // etaleEval P.f z = 0 ∧ z ∈ W}
  let χ (q : U) := localizedRealPoint G b q.val q.property
  let coord (q : U) : Z := ⟨etaleCoordinates P (χ q), etaleCoordinates_eq_zero P (χ q),
    etaleCoordinates_ne_zero P (χ q)⟩
  let lift (z : Z) := etalePoint P z.val z.property.1 z.property.2
  let baseHom := IsScalarTower.toAlgHom ℝ Γ(G, ⊤) (Localization.Away b)
  let point (z : Z) : points ℝ G ℝ := (realPointAlgHomEquiv G).symm ((lift z).comp baseHom)
  have point_eval (z : Z) (a : Γ(G, ⊤)) : realPointsEvaluation G (point z) a =
      lift z (algebraMap Γ(G, ⊤) (Localization.Away b) a) := by
    exact congrArg (fun φ : Γ(G, ⊤) →ₐ[ℝ] ℝ ↦ φ a) ((realPointAlgHomEquiv G).apply_symm_apply _)
  have point_mem (z : Z) : point z ∈ U := by
    change realPointsEvaluation G (point z) b ≠ 0
    rw [point_eval]
    exact ((IsLocalization.Away.algebraMap_isUnit b).map (lift z).toRingHom).ne_zero
  let back (z : Z) : U := ⟨point z, point_mem z⟩
  have hχ (z : Z) : χ (back z) = lift z := by
    apply IsLocalization.algHom_ext (Submonoid.powers b)
    ext a
    exact (localizedRealPoint_algebraMap G b (point z) (point_mem z) a).trans (point_eval z a)
  have hback (z : Z) : coord (back z) = z := by
    apply Subtype.ext
    exact (congrArg (etaleCoordinates P) (hχ z)).trans
      (etaleCoordinates_etalePoint P z.val z.property.1 z.property.2)
  have hcoord : Function.Injective coord := by
    intro q q' h
    have h' := etaleCoordinates_injective P (congrArg Subtype.val h)
    apply Subtype.ext
    apply realPointsEvaluation_injective G
    funext a
    simpa only [χ, localizedRealPoint_algebraMap] using
      congrArg (fun φ : Localization.Away b →ₐ[ℝ] ℝ ↦ φ (algebraMap Γ(G, ⊤) _ a)) h'
  have hcont_eval (c : Localization.Away b) : Continuous (fun q : U ↦ χ q c) := by
    obtain ⟨a, m, ha⟩ := exists_localizedRealPoint_div G b c
    have he : (fun q : U ↦ χ q c) = fun q : U ↦
        realPointsEvaluation G q.val a / realPointsEvaluation G q.val b ^ m :=
      funext fun q ↦ ha q.val q.property
    rw [he]
    exact ((continuous_realPointsEvaluation G a).comp continuous_subtype_val).div
      (((continuous_realPointsEvaluation G b).comp continuous_subtype_val).pow m)
      (fun q ↦ pow_ne_zero _ q.property)
  have lift_eval (a : Γ(G, ⊤)) : ∃ (r : (MvPolynomial (Fin n) ℝ)[X]) (m : ℕ),
      ∀ w : Z, realPointsEvaluation G (point w) a = etaleEval r w.val / etaleEval P.g w.val ^ m := by
    obtain ⟨r, m, hr⟩ := exists_etaleEval_div P (algebraMap Γ(G, ⊤) (Localization.Away b) a)
    refine ⟨r, m, fun w ↦ ?_⟩
    rw [point_eval, hr, show etaleCoordinates P (lift w) = w.val from
      etaleCoordinates_etalePoint P w.val w.property.1 w.property.2]
  let h : U ≃ₜ Z :=
    { toFun := coord
      invFun := back
      left_inv := fun q ↦ hcoord (hback (coord q))
      right_inv := hback
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact (continuous_pi fun i ↦ hcont_eval (algebraMap _ _ (MvPolynomial.X i))).prodMk
          (hcont_eval P.x)
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply (continuous_realPoints_iff G point).mpr
        intro a
        obtain ⟨r, m, hr⟩ := lift_eval a
        have hr' := funext hr
        rw [hr']
        exact ((continuous_iff_continuousAt.mpr (fun z ↦
            (analyticAt_etaleEval r z).continuousAt)).comp continuous_subtype_val).div
          (((continuous_iff_continuousAt.mpr (fun z ↦
            (analyticAt_etaleEval P.g z).continuousAt)).comp continuous_subtype_val).pow m)
          (fun z ↦ pow_ne_zero _ z.property.2) }
  let u := coord ⟨p, hp⟩
  obtain ⟨e, he, he_apply, he_an⟩ := exists_implicitChart u.property.1 hW u.property.2
    (analyticAt_etaleEval P.f u.val).contDiffAt
    (isInvertible_etaleEval_partial P.f u.val (etaleCoordinates_derivative_ne_zero P (χ ⟨p, hp⟩)))
  let V : TopologicalSpace.Opens (points ℝ G ℝ) := ⟨U, hU⟩
  let j : OpenPartialHomeomorph (points ℝ G ℝ) U :=
    (V.openPartialHomeomorphSubtypeCoe ⟨⟨p, hp⟩⟩).symm
  let chart := j.trans (h.toOpenPartialHomeomorph.trans e)
  have hjs : j.source = U := by simp [j, V]
  have hsource (q) (hq : q ∈ chart.source) : q ∈ U := hjs ▸ hq.1
  have hj (q) (hq : q ∈ U) : j q = ⟨q, hq⟩ := Subtype.ext (j.left_inv (hjs.symm ▸ hq))
  have htarget : chart.target = e.target := by
    simp [chart, j]
  choose m a ha using fun i : Fin n ↦ IsLocalization.Away.surj b
    (algebraMap (MvPolynomial (Fin n) ℝ) (Localization.Away b) (MvPolynomial.X i))
  refine ⟨chart, a, m, ?_, hsource, ?_, ?_, ?_⟩
  · change p ∈ j.source ∧ j p ∈ (h.toOpenPartialHomeomorph.trans e).source
    exact ⟨hjs.symm ▸ hp, by simpa [OpenPartialHomeomorph.trans_source, hj p hp, h, u] using he⟩
  · intro i q hq
    change e (coord (j q)) i = _
    rw [hj q (hsource q hq), he_apply]
    apply (eq_div_iff (pow_ne_zero _ (hsource q hq))).mpr
    change localizedRealPoint G b q (hsource q hq)
      (algebraMap (MvPolynomial (Fin n) ℝ) (Localization.Away b) (MvPolynomial.X i)) *
        realPointsEvaluation G q b ^ m i = realPointsEvaluation G q (a i)
    simpa only [map_mul, map_pow, localizedRealPoint_algebraMap] using
      congrArg (localizedRealPoint G b q (hsource q hq)) (ha i)
  · intro a x hx
    have hxe : x ∈ e.target := htarget ▸ hx
    obtain ⟨r, m, hr⟩ := lift_eval a
    have heq : (fun y ↦ realPointsEvaluation G (chart.symm y) a) =
        fun y ↦ etaleEval r (e.symm y).val / etaleEval P.g (e.symm y).val ^ m :=
      funext fun y ↦ hr (e.symm y)
    rw [heq]
    exact ((analyticAt_etaleEval r _).comp (he_an x hxe)).div
      (((analyticAt_etaleEval P.g _).comp (he_an x hxe)).pow m)
      (pow_ne_zero _ (e.symm x).property.2)
  · let : Algebra.IsStandardEtale (MvPolynomial (Fin n) ℝ) (Localization.Away b) := ⟨⟨P⟩⟩
    exact dualNumber_ext_of_localized_coordinates G b a m ha

/-- A regular-function chart whose localized coordinates determine lifts of real points
over the dual numbers. -/
theorem exists_realPointChart_with_tangentCoordinates [Smooth (G ↘ Spec (.of ℝ))]
    (p : points ℝ G ℝ) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph (points ℝ G ℝ) (Fin n → ℝ))
      (b : Γ(G, ⊤)) (a : Fin n → Γ(G, ⊤)) (m : Fin n → ℕ),
      p ∈ e.source ∧ (∀ q ∈ e.source, realPointsEvaluation G q b ≠ 0) ∧
      (∀ i, EqOn (fun q ↦ e q i)
        (fun q ↦ realPointsEvaluation G q (a i) / realPointsEvaluation G q b ^ m i) e.source) ∧
      (∀ c : Γ(G, ⊤), AnalyticOnNhd ℝ (fun x ↦ realPointsEvaluation G (e.symm x) c) e.target) ∧
      ∀ (φ ψ : Γ(G, ⊤) →ₐ[ℝ] DualNumber ℝ) (u : Fin n → DualNumber ℝ),
        (∀ c, (φ c).fst = (ψ c).fst) → (φ b).fst ≠ 0 →
        (∀ i, φ (a i) = u i * φ b ^ m i) → (∀ i, ψ (a i) = u i * ψ b ^ m i) → φ = ψ := by
  let : Algebra.Smooth ℝ Γ(G, ⊤) := smooth_coordinateAlgebra G
  let χ := realPointAlgHom G p
  let : (RingHom.ker χ.toRingHom).IsPrime := RingHom.ker_isPrime χ.toRingHom
  have h : (⟨RingHom.ker χ.toRingHom, inferInstance⟩ : PrimeSpectrum Γ(G, ⊤)) ∈
      Algebra.smoothLocus ℝ Γ(G, ⊤) := by rw [Algebra.smoothLocus_eq_univ]; trivial
  let : Algebra.IsSmoothAt ℝ (RingHom.ker χ.toRingHom) := h
  obtain ⟨b, hb, n, hAlg, hTower, hEtale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := ℝ) (p := RingHom.ker χ.toRingHom)
  let _ := hAlg
  let _ := hTower
  let _ := hEtale
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation
    (R := MvPolynomial (Fin n) ℝ) (S := Localization.Away b)
  obtain ⟨e, a, m, he, hnonzero, hfrac, han, hExt⟩ :=
    exists_realPointChart_of_standardEtale G b P p (fun hb' ↦ hb hb')
  exact ⟨n, e, b, a, m, he, hnonzero, hfrac, han, hExt⟩

/-- For a smooth affine real algebraic group, every real point has a chart for the
regular-function topology. On its source the chart coordinates are fractions of regular
functions with nonvanishing denominators. In the inverse chart every regular function
is real analytic. This is the local chart assertion of `unitary_shimura.real_points_lie_structure`.
-/
theorem exists_realPointChart [Smooth (G ↘ Spec (.of ℝ))] (p : points ℝ G ℝ) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph (points ℝ G ℝ) (Fin n → ℝ)) (b : Γ(G, ⊤)),
      p ∈ e.source ∧ (∀ q ∈ e.source, realPointsEvaluation G q b ≠ 0) ∧
      (∀ i, ∃ (a : Γ(G, ⊤)) (m : ℕ), EqOn (fun q ↦ e q i)
        (fun q ↦ realPointsEvaluation G q a / realPointsEvaluation G q b ^ m) e.source) ∧
      (∀ a : Γ(G, ⊤), AnalyticOnNhd ℝ (fun x ↦ realPointsEvaluation G (e.symm x) a) e.target) := by
  obtain ⟨n, e, b, a, m, he, hb, hfrac, han, _⟩ := exists_realPointChart_with_tangentCoordinates G p
  exact ⟨n, e, b, he, hb, fun i ↦ ⟨a i, m i, hfrac i⟩, han⟩

/-- A regular function on a smooth integral affine real group vanishing
on a nonempty open set in the regular-function topology is zero.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem regular_eq_zero_of_vanish_on_open [Smooth (G ↘ Spec (.of ℝ))] [IsDomain Γ(G, ⊤)]
    {U : Set (points ℝ G ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (a : Γ(G, ⊤))
    (ha : ∀ p ∈ U, realPointsEvaluation G p a = 0) : a = 0 := by
  obtain ⟨p, hp⟩ := hne
  let : Algebra.Smooth ℝ Γ(G, ⊤) := smooth_coordinateAlgebra G
  let χ := realPointAlgHom G p
  let q := RingHom.ker χ.toRingHom
  let : q.IsPrime := RingHom.ker_isPrime χ.toRingHom
  let : Algebra.IsSmoothAt ℝ q := by
    change (⟨q, inferInstance⟩ : PrimeSpectrum Γ(G, ⊤)) ∈ Algebra.smoothLocus ℝ Γ(G, ⊤)
    rw [Algebra.smoothLocus_eq_univ]
    trivial
  obtain ⟨b, hb, n, hAlg, hTower, hEtale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := ℝ) (p := q)
  let _ := hAlg
  let _ := hTower
  let _ := hEtale
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation
    (R := MvPolynomial (Fin n) ℝ) (S := Localization.Away b)
  have hb' : realPointsEvaluation G p b ≠ 0 := hb
  have hb0 : b ≠ 0 := fun h ↦ hb' (h.symm ▸ χ.map_zero)
  let : IsDomain (Localization.Away b) := IsLocalization.Away.isDomain _ hb0
  let χ₀ := localizedRealPoint G b p hb'
  let Z := {z : (Fin n → ℝ) × ℝ // etaleEval P.f z = 0 ∧ etaleEval P.g z ≠ 0}
  let lift (z : Z) := etalePoint P z.val z.property.1 z.property.2
  let baseHom := IsScalarTower.toAlgHom ℝ Γ(G, ⊤) (Localization.Away b)
  let point (z : Z) : points ℝ G ℝ := (realPointAlgHomEquiv G).symm ((lift z).comp baseHom)
  have hχ (ψ : Localization.Away b →ₐ[ℝ] ℝ) :
      lift ⟨etaleCoordinates P ψ, etaleCoordinates_eq_zero P ψ,
        etaleCoordinates_ne_zero P ψ⟩ = ψ := by
    apply etaleCoordinates_injective P
    exact etaleCoordinates_etalePoint P _ _ _
  have hpoint (z : Z) (c : Γ(G, ⊤)) : realPointsEvaluation G (point z) c =
      lift z (algebraMap Γ(G, ⊤) (Localization.Away b) c) :=
    congrArg (fun ψ : Γ(G, ⊤) →ₐ[ℝ] ℝ ↦ ψ c) ((realPointAlgHomEquiv G).apply_symm_apply _)
  have hc : Continuous point := by
    apply (continuous_realPoints_iff G point).mpr
    intro c
    obtain ⟨r, m, hr⟩ := exists_etaleEval_div P (algebraMap Γ(G, ⊤) (Localization.Away b) c)
    have he : (fun z ↦ realPointsEvaluation G (point z) c) =
        fun z : Z ↦ etaleEval r z.val / etaleEval P.g z.val ^ m := by
      funext z
      rw [hpoint, hr, show etaleCoordinates P (lift z) = z.val from
        etaleCoordinates_etalePoint P z.val z.property.1 z.property.2]
    rw [he]
    exact ((continuous_iff_continuousAt.mpr (fun z ↦
        (analyticAt_etaleEval r z).continuousAt)).comp continuous_subtype_val).div
      (((continuous_iff_continuousAt.mpr (fun z ↦
        (analyticAt_etaleEval P.g z).continuousAt)).comp continuous_subtype_val).pow m)
      (fun z ↦ pow_ne_zero _ z.property.2)
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp (hU.preimage hc)
  have hV₀ : etaleCoordinates P χ₀ ∈ V := by
    let z : Z := ⟨etaleCoordinates P χ₀, etaleCoordinates_eq_zero P χ₀,
      etaleCoordinates_ne_zero P χ₀⟩
    change z ∈ Subtype.val ⁻¹' V
    rw [hVU]
    have he : point z = p := by
      apply realPointsEvaluation_injective G
      funext c
      rw [hpoint, hχ χ₀]
      exact localizedRealPoint_algebraMap G b p hb' c
    change point z ∈ U
    rwa [he]
  have hinj := IsLocalization.injective (Localization.Away b)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hb0)
  apply hinj
  rw [map_zero]
  refine eq_zero_of_forall_realAlgHom_of_standardEtale P χ₀ _ V hV hV₀ fun ψ hψ ↦ ?_
  let z : Z := ⟨etaleCoordinates P ψ, etaleCoordinates_eq_zero P ψ,
    etaleCoordinates_ne_zero P ψ⟩
  have hz : z ∈ point ⁻¹' U := hVU ▸ hψ
  have hLift : lift z = ψ := hχ ψ
  simpa only [hpoint, hLift] using ha (point z) hz

/-- A morphism of affine real schemes into a smooth integral real group
is dominant if its real image contains a nonempty open set.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem isDominant_of_open_realPoints_range [Smooth (G ↘ Spec (.of ℝ))]
    [IsDomain Γ(G, ⊤)] {X : Over (Spec (.of ℝ))} [IsAffine X.left]
    (f : X ⟶ G.asOver (Spec (.of ℝ))) {U : Set (points ℝ G ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hf : ∀ p ∈ U, ∃ q : specOver ℝ ℝ ⟶ X, q ≫ f = p) : IsDominant f.left := by
  have hker : RingHom.ker f.left.appTop.hom = ⊥ := by
    apply (RingHom.ker_eq_bot_iff_eq_zero f.left.appTop.hom).mpr
    intro a ha
    apply regular_eq_zero_of_vanish_on_open G hU hne a
    intro p hp
    obtain ⟨q, rfl⟩ := hf p hp
    change (ΓSpecIso (.of ℝ)).hom ((q.left ≫ f.left).appTop a) = 0
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change f.left.appTop a = 0 at ha
    rw [ha, map_zero]
    exact (ΓSpecIso (.of ℝ)).hom.hom.map_zero
  have : IsDominant (Spec.map f.left.appTop) := by
    constructor
    change DenseRange (PrimeSpectrum.comap f.left.appTop.hom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, hker]
    exact bot_le
  let : IsAffine (G.asOver (Spec (.of ℝ))).left := inferInstanceAs (IsAffine G)
  have : IsDominant (X.left.isoSpec.inv ≫ f.left) := by
    rw [← Scheme.isoSpec_inv_naturality]
    infer_instance
  exact IsDominant.of_comp X.left.isoSpec.inv f.left

end RealPointCharts

end Langlands.RealCoveringGroups
