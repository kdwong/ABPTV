import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsAtlas
import LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion
import LanglandsLean.AlgebraicGroups.LinearAlgebraicGroups.InvariantDerivations
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Real-point Lie structures and the tangent comparison

The imported atlas consists of left translates of a regular-function chart at the identity.
Differentiating evaluations of regular functions gives the map to points over the dual numbers.

## Knowledge base

The home entries are `unitary_shimura.real_points_smooth_closed_embedding` and
`unitary_shimura.real_points_lie_structure`.
-/

noncomputable section

open Set Filter
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry
open scoped Topology ContDiff CategoryTheory.MonObj TensorProduct Manifold

namespace Langlands.RealCoveringGroups

section CoordinateHopfAlgebra

variable (R : CommRingCat.{0}) (G : Scheme.{0}) [G.Over (Spec R)]
  [GrpObj (G.asOver (Spec R))] [IsAffine G]

private abbrev coordinateBialgebra : Bialgebra R Γ(G, ⊤) := inferInstance

set_option backward.isDefEq.respectTransparency false in
private def coordinateHopfSpecIso :
    Grp.mk ((Spec Γ(G, ⊤)).asOver (Spec R)) ≅ Grp.mk (G.asOver (Spec R)) := by
  let X := op (CommAlgCat.of R Γ(G, ⊤))
  let F := AlgebraicGeometry.algSpec R
  let : F.Braided := AlgebraicGeometry.braidedAlgSpec (R := R)
  let ff := AlgebraicGeometry.algSpec.fullyFaithful (R := R)
  let H := G.asOver (Spec R)
  let e : H ≅ F.obj X := G.isoSpec.asOver (Spec R)
  let : GrpObj (F.obj X) := .ofIso e
  let : GrpObj X := ff.grpObj X
  change F.mapGrp.obj (Grp.mk X) ≅ Grp.mk H
  refine Grp.mkIso e.symm ?_ ?_
  · change (Functor.LaxMonoidal.ε F ≫ F.map (ff.preimage
      (Functor.OplaxMonoidal.η F ≫ η[F.obj X]))) ≫ e.inv = η[H]
    rw [ff.map_preimage]
    simp only [Functor.Monoidal.ε_η_assoc]
    change (η[H] ≫ e.hom) ≫ e.inv = η[H]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · change (Functor.LaxMonoidal.μ F X X ≫ F.map (ff.preimage
      (Functor.OplaxMonoidal.δ F X X ≫ μ[F.obj X]))) ≫ e.inv = _
    rw [ff.map_preimage]
    simp only [Functor.Monoidal.μ_δ_assoc]
    change ((MonoidalCategoryStruct.tensorHom e.inv e.inv ≫ μ[H]) ≫ e.hom) ≫ e.inv = _
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.symm_hom]

set_option backward.isDefEq.respectTransparency false in
private def coordinateConvolutionEquiv {B : Type} [CommRing B] [Algebra R B] :
    ((Spec (.of B)).asOver (Spec R) ⟶ G.asOver (Spec R)) ≃*
      WithConv (Γ(G, ⊤) →ₐ[R] B) := by
  let e := coordinateHopfSpecIso R G
  let f := e.hom.hom.hom
  let i := e.inv.hom.hom
  have hif : i ≫ f = 𝟙 _ := congrArg (fun h ↦ h.hom.hom) e.inv_hom_id
  have hfi : f ≫ i = 𝟙 _ := congrArg (fun h ↦ h.hom.hom) e.hom_inv_id
  let equiv : ((Spec (.of B)).asOver (Spec R) ⟶ G.asOver (Spec R)) ≃*
      ((Spec (.of B)).asOver (Spec R) ⟶ (Spec Γ(G, ⊤)).asOver (Spec R)) :=
    { toFun := fun p ↦ p ≫ i
      invFun := fun p ↦ p ≫ f
      left_inv := fun p ↦ by
        change (p ≫ i) ≫ f = p
        rw [Category.assoc, hif, Category.comp_id]
      right_inv := fun p ↦ by
        change (p ≫ f) ≫ i = p
        rw [Category.assoc, hfi, Category.comp_id]
      map_mul' := fun p q ↦ MonObj.mul_comp p q i }
  exact equiv.trans (Spec.mapMulEquiv (R := R) (S := Γ(G, ⊤)) (T := B)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem coordinateConvolutionEquiv_apply {B : Type} [CommRing B] [Algebra R B]
    (p : (Spec (.of B)).asOver (Spec R) ⟶ G.asOver (Spec R)) (a : Γ(G, ⊤)) :
    (coordinateConvolutionEquiv R G p).ofConv a =
      (p.left.appTop ≫ (Scheme.ΓSpecIso (.of B)).hom) a := by
  change (Spec.preimage (p.left ≫ G.toSpecΓ)) a = _
  refine congrArg (fun h : Γ(G, ⊤) ⟶ CommRingCat.of B ↦ h a) ?_
  apply Spec.map_injective
  rw [Spec.map_preimage]
  apply AlgebraicGeometry.ext_of_isAffine (Y := Spec Γ(G, ⊤))
  apply (cancel_mono (Scheme.ΓSpecIso (.of B)).hom).mp
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem coordinateCounit_eq_unitEvaluation (a : Γ(G, ⊤)) :
    letI := coordinateBialgebra R G
    Bialgebra.counitAlgHom R Γ(G, ⊤) a =
      (η[G.asOver (Spec R)].left.appTop ≫ (Scheme.ΓSpecIso R).hom) a := by
  let : Bialgebra R Γ(G, ⊤) := coordinateBialgebra R G
  let e := coordinateHopfSpecIso R G
  let i := e.inv.hom.hom
  have h := congrArg (fun f ↦ f.left) (IsMonHom.one_hom (f := i))
  change η[G.asOver (Spec R)].left ≫ G.toSpecΓ = _ at h
  rw [AlgebraicGeometry.one_spec_asOver_spec_left] at h
  have hΓ := congrArg (fun f : Spec R ⟶ Spec Γ(G, ⊤) ↦
    f.appTop ≫ (Scheme.ΓSpecIso R).hom) h
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality] at hΓ
  have he : (Scheme.ΓSpecIso Γ(G, ⊤)).hom ≫
      (η[G.asOver (Spec R)].left.appTop ≫ (Scheme.ΓSpecIso R).hom) =
        (Scheme.ΓSpecIso Γ(G, ⊤)).hom ≫ CommRingCat.ofHom
          (Bialgebra.counitAlgHom R Γ(G, ⊤) : Γ(G, ⊤) →+* R) := by
    simpa only [Category.assoc, CommRingCat.of_carrier] using hΓ
  apply congrArg (fun f : Γ(G, ⊤) ⟶ R ↦ f a)
  exact ((cancel_epi (Scheme.ΓSpecIso Γ(G, ⊤)).hom).mp he).symm

omit [GrpObj (G.asOver (Spec R))] in
private theorem coordinateAlgebra_eq_evaluationAlgebra :
    (inferInstance : Algebra R Γ(G, ⊤)) =
      AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R)) := by
  apply Algebra.algebra_ext
  intro r
  have h : G.isoSpec.inv ≫ (G ↘ Spec R) =
      Spec.map (AlgHomPointsPresheaf.overGammaMap R (G.asOver (Spec R))) := by
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have he : (Spec.fullyFaithful.preimage (G.isoSpec.inv ≫ (G ↘ Spec R))).unop =
      AlgHomPointsPresheaf.overGammaMap R (G.asOver (Spec R)) := by
    apply Spec.map_injective
    exact (Spec.map_preimage_unop _).trans h
  change (algebraMap R Γ(G, ⊤)) r =
    (AlgHomPointsPresheaf.overGammaMap R (G.asOver (Spec R))) r
  rw [AlgebraicGeometry.algebraMap_presheafObj, he]
  rfl

local instance realPointCoordinateBialgebraInstance : Bialgebra R Γ(G, ⊤) :=
  coordinateBialgebra R G
local instance (priority := high) realPointCoordinateAlgebraInstance : Algebra R Γ(G, ⊤) :=
  (coordinateBialgebra R G).toAlgebra

set_option quotPrecheck false in
local notation "A" => (Γ(G, ⊤) : Type)
set_option quotPrecheck false in
local notation "P" => ((Spec R).asOver (Spec R) ⟶ G.asOver (Spec R))

private def coordinatePointAlgHom {B : Type} [CommRing B] [Algebra R B]
    (g : (Spec (.of B)).asOver (Spec R) ⟶ G.asOver (Spec R)) : A →ₐ[R] B :=
  ((coordinateConvolutionEquiv R G (B := B)).toFun g).ofConv

set_option backward.isDefEq.respectTransparency false in
private theorem coordinatePointAlgHom_mul {B : Type} [CommRing B] [Algebra R B]
    (g q : (Spec (.of B)).asOver (Spec R) ⟶ G.asOver (Spec R)) (a : A) :
    coordinatePointAlgHom R G (g * q) a =
      Algebra.TensorProduct.lift (coordinatePointAlgHom R G g) (coordinatePointAlgHom R G q)
        (fun _ _ ↦ Commute.all ..) (Coalgebra.comul (R := R) a) := by
  let e := coordinateConvolutionEquiv R G (B := B)
  have h := congrArg (fun c : WithConv (A →ₐ[R] B) ↦ c.ofConv a) (e.toMulHom.map_mul' g q)
  exact h.trans (AlgHom.convMul_apply (e.toFun g) (e.toFun q) a)

private abbrev coordinatePointEvaluation (g : P) : A →ₐ[R] R := coordinatePointAlgHom R G g

private theorem coordinatePointEvaluation_apply (g : P) (a : A) :
    coordinatePointEvaluation R G g a =
      (g.left.appTop ≫ (Scheme.ΓSpecIso R).hom) a :=
  coordinateConvolutionEquiv_apply R G g a

private def coordinateLeftTranslation (g : P) : A →ₗ[R] A :=
  ((TensorProduct.lid R A).toLinearMap.comp
    ((coordinatePointEvaluation R G g).toLinearMap.rTensor A)).comp Coalgebra.comul

private theorem coordinateLeftTranslation_evaluation (g q : P) (a : A) :
    coordinatePointEvaluation R G q (coordinateLeftTranslation R G g a) =
      coordinatePointEvaluation R G (g * q) a := by
  let gEval := coordinatePointEvaluation R G g
  let qEval := coordinatePointEvaluation R G q
  let f := Algebra.TensorProduct.lift gEval qEval (fun _ _ ↦ Commute.all ..)
  have hf (t : A ⊗[R] A) :
      qEval (TensorProduct.lid R A (gEval.toLinearMap.rTensor A t)) = f t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [f, LinearMap.rTensor_tmul, smul_eq_mul]
    | add t s ht hs => simp [map_add, ht, hs]
  change qEval (TensorProduct.lid R A (gEval.toLinearMap.rTensor A (Coalgebra.comul a))) = _
  rw [hf]
  exact (coordinatePointAlgHom_mul R G g q a).symm

private theorem coordinateLeftTranslation_directional (g : P) (d : A →ₗ[R] R) (a : A) :
    d (coordinateLeftTranslation R G g a) =
      coordinatePointEvaluation R G g (TensorProduct.rid R A (d.lTensor A (Coalgebra.comul a))) := by
  let gEval := coordinatePointEvaluation R G g
  have h (t : A ⊗[R] A) :
      d (TensorProduct.lid R A (gEval.toLinearMap.rTensor A t)) =
        gEval (TensorProduct.rid R A (d.lTensor A t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, smul_eq_mul, mul_comm]
    | add t s ht hs => simp [map_add, ht, hs]
  exact h (Coalgebra.comul a)

end CoordinateHopfAlgebra

section RealPointTangent

variable (G : Scheme) [G.Over (Spec (.of ℝ))]
  [GrpObj (Scheme.asOver G (Spec (.of ℝ)))] [IsAffine G] [Smooth (G ↘ Spec (.of ℝ))]

local instance tangentSourceRealPointsTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G
local instance tangentSourceRealPointsChartedSpace :
    ChartedSpace (Fin (realPointsDimension G) → ℝ) (points ℝ G ℝ) :=
  realPointsChartedSpace G
local instance tangentSourceCoordinateAlgebra : Algebra ℝ Γ(G, ⊤) :=
  AlgHomPointsPresheaf.gammaAlgebra (.of ℝ) (Scheme.asOver G (Spec (.of ℝ)))

private def realPointTangentAlgHom (p : points ℝ G ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) p) :
    Γ(G, ⊤) →ₐ[ℝ] DualNumber ℝ := by
  let ev (a : Γ(G, ⊤)) (q : points ℝ G ℝ) := pointAlgHom G q a
  let D : (points ℝ G ℝ → ℝ) → ∀ q : points ℝ G ℝ,
      TangentSpace 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) q →L[ℝ] ℝ :=
    mvfderiv 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
  have hD (a : Γ(G, ⊤)) : MDifferentiableAt 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
      𝓘(ℝ, ℝ) (ev a) p :=
    ((contMDiff_realPointsEvaluation G a).contMDiffAt).mdifferentiableAt (by simp)
  have h0 : ev 0 = fun _ ↦ (0 : ℝ) := funext fun q ↦ map_zero (pointAlgHom G q)
  have h1 : ev 1 = fun _ ↦ (1 : ℝ) := funext fun q ↦ map_one (pointAlgHom G q)
  exact
    { toFun := fun a ↦ ⟨ev a p, D (ev a) p v⟩
      map_zero' := by
        apply TrivSqZeroExt.ext
        · exact map_zero (pointAlgHom G p)
        · change D (ev 0) p v = 0
          simp only [D, h0, mvfderiv_const, zero_apply]
      map_one' := by
        apply TrivSqZeroExt.ext
        · exact map_one (pointAlgHom G p)
        · change D (ev 1) p v = 0
          simp only [D, h1, mvfderiv_const, zero_apply]
      map_add' a b := by
        apply TrivSqZeroExt.ext
        · exact map_add (pointAlgHom G p) a b
        · change D (ev (a + b)) p v = D (ev a) p v + D (ev b) p v
          have h : ev (a + b) = ev a + ev b := funext fun q ↦ map_add (pointAlgHom G q) a b
          simp only [D, h, mvfderiv_add (hD a) (hD b), add_apply]
      map_mul' a b := by
        apply TrivSqZeroExt.ext
        · exact map_mul (pointAlgHom G p) a b
        · change D (ev (a * b)) p v = ev a p * D (ev b) p v + D (ev a) p v * ev b p
          have h : ev (a * b) = ev a * ev b := funext fun q ↦ map_mul (pointAlgHom G q) a b
          simp only [D, h, mvfderiv_mul (hD a) (hD b), add_apply,
            smul_apply, smul_eq_mul, mul_comm]
      commutes' r := by
        apply TrivSqZeroExt.ext
        · exact (pointAlgHom G p).commutes r
        · change D (ev (algebraMap ℝ Γ(G, ⊤) r)) p v = 0
          have h : ev (algebraMap ℝ Γ(G, ⊤) r) = fun _ ↦ r :=
            funext fun q ↦ (pointAlgHom G q).commutes r
          simp only [D, h, mvfderiv_const, zero_apply] }

/-- An ordinary tangent vector determines a point over the dual numbers above the
original real point. Its constant and infinitesimal coefficients on a regular function
are evaluation and differentiation, respectively. -/
def realPointTangent (p : points ℝ G ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) p) :
    {q : points ℝ G (DualNumber ℝ) //
      points.map ℝ G (TrivSqZeroExt.fstHom ℝ ℝ ℝ) q = p} := by
  let q := (pointAlgHomEquiv (R := DualNumber ℝ) G).symm (realPointTangentAlgHom G p v)
  refine ⟨q, ?_⟩
  apply (pointAlgHomEquiv (R := ℝ) G).injective
  change pointAlgHom G (points.map ℝ G (TrivSqZeroExt.fstHom ℝ ℝ ℝ) q) = pointAlgHom G p
  rw [pointAlgHom_points_map]
  have hq : pointAlgHom G q = realPointTangentAlgHom G p v :=
    (pointAlgHomEquiv (R := DualNumber ℝ) G).apply_symm_apply _
  rw [hq]
  ext a
  rfl

private theorem pointAlgHom_realPointTangent (p : points ℝ G ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) p) :
    pointAlgHom G (realPointTangent G p v).val = realPointTangentAlgHom G p v :=
  (pointAlgHomEquiv G).apply_symm_apply _

private theorem mvfderiv_evaluation_one_eq_fderiv (a : Γ(G, ⊤))
    (w : TangentSpace 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) (1 : points ℝ G ℝ)) :
    mvfderiv 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
      (fun q ↦ realPointsEvaluation G q a) (1 : points ℝ G ℝ) w =
    fderiv ℝ (fun z ↦ realPointsEvaluation G ((realPointsIdentityChart G).symm z) a)
      (realPointsIdentityChart G (1 : points ℝ G ℝ)) w := by
  let p : points ℝ G ℝ := 1
  let e := realPointsIdentityChart G
  let x := e p
  let ev (a : Γ(G, ⊤)) (z : Fin (realPointsDimension G) → ℝ) :=
    realPointsEvaluation G (e.symm z) a
  change mvfderiv 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
    (fun q ↦ realPointsEvaluation G q a) p w = fderiv ℝ (ev a) x w
  have hd : MDifferentiableAt 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
      𝓘(ℝ, ℝ) (fun q ↦ realPointsEvaluation G q a) p :=
    (contMDiff_realPointsEvaluation G a).contMDiffAt.mdifferentiableAt (by simp)
  let I := 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
  let f := fun q ↦ realPointsEvaluation G q a
  have hmf : mfderiv I 𝓘(ℝ, ℝ) f p =
      fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) p f) (Set.range I) (extChartAt I p p) :=
    if_pos hd
  change mvfderiv I f p w = _
  rw [mvfderiv, hmf]
  have hr : Set.range I = Set.univ := Set.range_id
  rw [hr, fderivWithin_univ]
  change fderiv ℝ (fun z ↦ realPointsEvaluation G
    ((translatedRealPointChart G e p).symm z) a) (translatedRealPointChart G e p p) w = _
  simp only [p, x, ev, translatedRealPointChart_symm_apply, translatedRealPointChart_apply,
    one_mul, inv_one]

/-- Differentials of regular functions separate tangent vectors at the identity.
Consequently the comparison to points over the dual numbers is injective there. -/
theorem injective_realPointTangent_one :
    Function.Injective (realPointTangent G (1 : points ℝ G ℝ)) := by
  intro u v huv
  let p : points ℝ G ℝ := 1
  let e := realPointsIdentityChart G
  let x := e p
  let u' : Fin (realPointsDimension G) → ℝ := u
  let v' : Fin (realPointsDimension G) → ℝ := v
  let ev (a : Γ(G, ⊤)) (z : Fin (realPointsDimension G) → ℝ) :=
    realPointsEvaluation G (e.symm z) a
  obtain ⟨b, he, hb, hfrac, han⟩ := realPointsIdentityChart_properties G
  have hx : x ∈ e.target := e.map_source he
  have hD (a) : DifferentiableAt ℝ (ev a) x := (han a x hx).differentiableAt
  have h (a) : fderiv ℝ (ev a) x u' = fderiv ℝ (ev a) x v' := by
    have h' := congrArg (fun q ↦ (pointAlgHom G q.val a).snd) huv
    rw [pointAlgHom_realPointTangent, pointAlgHom_realPointTangent] at h'
    exact (mvfderiv_evaluation_one_eq_fderiv G a u).symm.trans
      (h'.trans (mvfderiv_evaluation_one_eq_fderiv G a v))
  change u' = v'
  funext i
  obtain ⟨a, m, hi⟩ := hfrac i
  let l := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (realPointsDimension G) ↦ ℝ) i
  have heq : (fun z ↦ l z * (ev b z) ^ m) =ᶠ[𝓝 x] ev a := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz
    have hs := e.map_target hz
    have h' := hi hs
    change e (e.symm z) i = ev a z / ev b z ^ m at h'
    rw [e.right_inv hz] at h'
    exact (eq_div_iff (pow_ne_zero _ (hb _ hs))).mp h'
  have hp : fderiv ℝ (fun z ↦ ev b z ^ m) x u' = fderiv ℝ (fun z ↦ ev b z ^ m) x v' := by
    change fderiv ℝ ((ev b) ^ m) x u' = fderiv ℝ ((ev b) ^ m) x v'
    rw [fderiv_pow m (hD b)]
    simp only [smul_apply, h b]
  have hf := h a
  have hpow : DifferentiableAt ℝ (fun z ↦ ev b z ^ m) x := (hD b).pow m
  rw [← heq.fderiv_eq, fderiv_fun_mul l.differentiableAt hpow, l.fderiv] at hf
  simp only [add_apply, smul_apply, smul_eq_mul, hp] at hf
  have hcancel : l u' = l v' :=
    mul_left_cancel₀ (pow_ne_zero m (hb _ (e.map_target hx))) (add_left_cancel hf)
  exact hcancel

private theorem realPointTangentAlgHom_coordinate_one
    (a b : Γ(G, ⊤)) (m : ℕ) (i : Fin (realPointsDimension G))
    (hb : ∀ q ∈ (realPointsIdentityChart G).source, realPointsEvaluation G q b ≠ 0)
    (hi : EqOn (fun q ↦ realPointsIdentityChart G q i)
      (fun q ↦ realPointsEvaluation G q a / realPointsEvaluation G q b ^ m)
      (realPointsIdentityChart G).source)
    (v : TangentSpace 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) (1 : points ℝ G ℝ)) :
    let u : DualNumber ℝ := ⟨realPointsIdentityChart G (1 : points ℝ G ℝ) i, v i⟩
    realPointTangentAlgHom G 1 v a = u * realPointTangentAlgHom G 1 v b ^ m := by
  dsimp only
  let p : points ℝ G ℝ := 1
  let e := realPointsIdentityChart G
  let x := e p
  let ev (c : Γ(G, ⊤)) (z : Fin (realPointsDimension G) → ℝ) :=
    realPointsEvaluation G (e.symm z) c
  obtain ⟨_, he, _, _, han⟩ := realPointsIdentityChart_properties G
  have hx : x ∈ e.target := e.map_source he
  have hval (c : Γ(G, ⊤)) : ev c x = realPointsEvaluation G p c :=
    congrArg (fun q ↦ realPointsEvaluation G q c) (e.left_inv he)
  let l := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (realPointsDimension G) ↦ ℝ) i
  have hprod : (fun z ↦ l z * ev (b ^ m) z) =ᶠ[𝓝 x] ev a := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz
    have hs := e.map_target hz
    have h' := hi hs
    change e (e.symm z) i = ev a z / ev b z ^ m at h'
    rw [e.right_inv hz] at h'
    have hbpow : ev (b ^ m) z = ev b z ^ m := map_pow (pointAlgHom G (e.symm z)) b m
    change z i * ev (b ^ m) z = ev a z
    rw [hbpow]
    exact (eq_div_iff (pow_ne_zero _ (hb _ hs))).mp h'
  rw [← map_pow]
  apply TrivSqZeroExt.ext
  · change realPointsEvaluation G p a = x i * realPointsEvaluation G p (b ^ m)
    simpa only [hval, l, ContinuousLinearMap.proj_apply] using hprod.eq_of_nhds.symm
  · let D (c : Γ(G, ⊤)) := mvfderiv 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
      (fun q ↦ realPointsEvaluation G q c) p v
    change D a = x i * D (b ^ m) + v i * realPointsEvaluation G p (b ^ m)
    have hD (c : Γ(G, ⊤)) : D c = fderiv ℝ (ev c) x v :=
      mvfderiv_evaluation_one_eq_fderiv G c v
    have hbD : DifferentiableAt ℝ (ev (b ^ m)) x := (han _ x hx).differentiableAt
    rw [hD, hD, ← hprod.fderiv_eq, fderiv_fun_mul l.differentiableAt hbD, l.fderiv]
    simp only [hval]
    change x i * fderiv ℝ (ev (b ^ m)) x v + realPointsEvaluation G p (b ^ m) * v i = _
    rw [mul_comm (realPointsEvaluation G p (b ^ m))]

/-- Every algebraic tangent vector of a smooth affine real group at the identity
is the image of an ordinary tangent vector on its original real-point group. -/
theorem surjective_realPointTangent_one :
    Function.Surjective (realPointTangent G (1 : points ℝ G ℝ)) := by
  intro q
  let p : points ℝ G ℝ := 1
  let φ := pointAlgHom G q.val
  obtain ⟨b, a, m, he, hb, hfrac, _, hExt⟩ := realPointsIdentityChart_tangentCoordinates G
  have hφ (c : Γ(G, ⊤)) : (φ c).fst = realPointsEvaluation G p c := by
    have h := congrArg (fun r ↦ pointAlgHom G r c) q.property
    rw [pointAlgHom_points_map] at h
    exact h
  have hφb : (φ b).fst ≠ 0 := by rw [hφ]; exact hb p he
  let u (i : Fin (realPointsDimension G)) := φ (a i) * (φ b ^ m i)⁻¹
  have hφu (i) : φ (a i) = u i * φ b ^ m i := by
    have h : (φ b ^ m i).fst ≠ 0 := by
      rw [TrivSqZeroExt.fst_pow]
      exact pow_ne_zero _ hφb
    simp only [u, mul_assoc, TrivSqZeroExt.inv_mul_cancel h, mul_one]
  let v : TangentSpace 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) p := fun i ↦ (u i).snd
  let ψ := realPointTangentAlgHom G p v
  have hu (i) : u i = ⟨realPointsIdentityChart G p i, v i⟩ := by
    apply TrivSqZeroExt.ext
    · have h := congrArg TrivSqZeroExt.fst (hφu i)
      simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, hφ] at h
      exact ((eq_div_iff (pow_ne_zero _ (hb p he))).mpr h.symm).trans (hfrac i he).symm
    · rfl
  have hψu (i) : ψ (a i) = u i * ψ b ^ m i := by
    rw [hu i]
    exact realPointTangentAlgHom_coordinate_one G (a i) b (m i) i hb (hfrac i) v
  have h : φ = ψ := hExt φ ψ u (fun c ↦ hφ c) hφb hφu hψu
  refine ⟨v, Subtype.ext ?_⟩
  apply (pointAlgHomEquiv (R := DualNumber ℝ) G).injective
  change pointAlgHom G (realPointTangent G p v).val = φ
  rw [pointAlgHom_realPointTangent]
  exact h.symm

section IdentityDerivations

local instance tangentIdentityEvaluationAlgebra : Algebra Γ(G, ⊤) ℝ :=
  (pointAlgHom G (1 : points ℝ G ℝ)).toRingHom.toAlgebra

local notation "I" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
local notation "p" => (1 : points ℝ G ℝ)

private def identityDerivationOfTangent (v : TangentSpace I p) :
    Derivation ℝ Γ(G, ⊤) ℝ where
  toFun a := (realPointTangentAlgHom G p v a).snd
  map_add' a b := congrArg TrivSqZeroExt.snd (map_add (realPointTangentAlgHom G p v) a b)
  map_smul' r a := by
    change (realPointTangentAlgHom G p v (r • a)).snd =
      r • (realPointTangentAlgHom G p v a).snd
    rw [map_smul, TrivSqZeroExt.snd_smul]
  map_one_eq_zero' := congrArg TrivSqZeroExt.snd (map_one (realPointTangentAlgHom G p v))
  leibniz' a b := by
    let f := realPointTangentAlgHom G p v
    change (f (a * b)).snd = (f a).fst * (f b).snd + (f b).fst * (f a).snd
    rw [map_mul, DualNumber.snd_mul, mul_comm (f a).snd]

private def identityDualAlgHomOfDerivation (d : Derivation ℝ Γ(G, ⊤) ℝ) :
    Γ(G, ⊤) →ₐ[ℝ] DualNumber ℝ where
  toFun a := ⟨pointAlgHom G p a, d a⟩
  map_zero' := TrivSqZeroExt.ext (map_zero (pointAlgHom G p)) (map_zero d)
  map_one' := TrivSqZeroExt.ext (map_one (pointAlgHom G p)) d.map_one_eq_zero
  map_add' a b := TrivSqZeroExt.ext (map_add (pointAlgHom G p) a b) (map_add d a b)
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul (pointAlgHom G p) a b
    · change d (a * b) = pointAlgHom G p a * d b + d a * pointAlgHom G p b
      rw [mul_comm (d a)]
      exact d.leibniz a b
  commutes' r := by
    apply TrivSqZeroExt.ext
    · exact (pointAlgHom G p).commutes r
    · exact d.map_algebraMap r

private def identityDerivationLinearMap : TangentSpace I p →ₗ[ℝ] Derivation ℝ Γ(G, ⊤) ℝ where
  toFun := identityDerivationOfTangent G
  map_add' u v := by
    apply Derivation.ext
    intro a
    exact map_add (mvfderiv I (fun q ↦ realPointsEvaluation G q a) p) u v
  map_smul' r v := by
    apply Derivation.ext
    intro a
    exact map_smul (mvfderiv I (fun q ↦ realPointsEvaluation G q a) p) r v

/-- Ordinary tangent vectors at the identity of the original real-point group
are linearly equivalent to real derivations of the coordinate algebra at
evaluation at the identity. -/
def realPointTangentDerivationEquiv :
    TangentSpace I p ≃ₗ[ℝ] Derivation ℝ Γ(G, ⊤) ℝ :=
  LinearEquiv.ofBijective (identityDerivationLinearMap G) (by
    constructor
    · intro u v h
      apply injective_realPointTangent_one G
      apply Subtype.ext
      apply (pointAlgHomEquiv (R := DualNumber ℝ) G).injective
      change pointAlgHom G (realPointTangent G p u).val =
        pointAlgHom G (realPointTangent G p v).val
      rw [pointAlgHom_realPointTangent, pointAlgHom_realPointTangent]
      apply AlgHom.ext
      intro a
      apply TrivSqZeroExt.ext
      · rfl
      · exact Derivation.congr_fun h a
    · intro d
      let q := (pointAlgHomEquiv (R := DualNumber ℝ) G).symm
        (identityDualAlgHomOfDerivation G d)
      have hq : pointAlgHom G q = identityDualAlgHomOfDerivation G d :=
        (pointAlgHomEquiv (R := DualNumber ℝ) G).apply_symm_apply _
      have hred : points.map ℝ G (TrivSqZeroExt.fstHom ℝ ℝ ℝ) q = p := by
        apply (pointAlgHomEquiv (R := ℝ) G).injective
        change pointAlgHom G (points.map ℝ G (TrivSqZeroExt.fstHom ℝ ℝ ℝ) q) = pointAlgHom G p
        rw [pointAlgHom_points_map, hq]
        rfl
      obtain ⟨v, hv⟩ := surjective_realPointTangent_one G ⟨q, hred⟩
      refine ⟨v, Derivation.ext fun a ↦ ?_⟩
      have h := congrArg (fun t ↦ pointAlgHom G t.val) hv
      rw [pointAlgHom_realPointTangent, hq] at h
      exact congrArg (fun f ↦ (f a).snd) h)

/-- The algebraic derivation is the directional derivative of regular evaluation. -/
@[simp]
theorem realPointTangentDerivationEquiv_apply (v : TangentSpace I p) (a : Γ(G, ⊤)) :
    realPointTangentDerivationEquiv G v a =
      mvfderiv I (fun q ↦ realPointsEvaluation G q a) p v := rfl

end IdentityDerivations

section RealPointLieComparison

open Langlands.LinearAlgebraicGroups

local notation "I" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
local notation "p" => (1 : points ℝ G ℝ)
set_option quotPrecheck false in
local notation "A" => (Γ(G, ⊤) : Type)

local instance realPointLieCoordinateBialgebra : Bialgebra ℝ A :=
  coordinateBialgebra (.of ℝ) G
local instance (priority := high) realPointLieCoordinateAlgebra : Algebra ℝ A :=
  (realPointLieCoordinateBialgebra G).toAlgebra
local instance realPointLieCounitAlgebra : Algebra A ℝ := counitAlgebra ℝ A
local instance realPointLieComparisonGroup : LieGroup I ∞ (points ℝ G ℝ) := realPoints_lieGroup G
local instance realPointLieComparisonT2 : T2Space (points ℝ G ℝ) := realPoints_t2Space G
local instance realPointLieComparisonMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

omit [Smooth (G ↘ Spec (.of ℝ))] in
private theorem realPointCounitAlgebra_eq_evaluation :
    realPointLieCounitAlgebra G = tangentIdentityEvaluationAlgebra G := by
  apply Algebra.algebra_ext
  intro a
  change Bialgebra.counitAlgHom ℝ A a = pointAlgHom G p a
  rw [coordinateCounit_eq_unitEvaluation (.of ℝ) G]
  have h : (p).left = η[G.asOver (Spec (.of ℝ))].left := by
    rw [CategoryTheory.Hom.one_def, Over.comp_left, Over.toUnit_left]
    change Spec.map (CommRingCat.ofHom (algebraMap ℝ ℝ)) ≫ _ = _
    simp
  change _ = ((p).left.appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom) a
  rw [h]
  rfl

local instance identityDerivationsModuleWithAlgebras {C : Type} [CommRing C]
    (S : Algebra ℝ C) (U : Algebra C ℝ) :
    Module ℝ (letI := S; letI := U; Derivation ℝ C ℝ) := by
  let := S
  let := U
  exact Derivation.instModule

private def derivationCongrAlgebras {C : Type} [CommRing C] {S T : Algebra ℝ C}
    {U V : Algebra C ℝ} (h : S = T) (h' : U = V) :
    (letI := S; letI := U; Derivation ℝ C ℝ) ≃ₗ[ℝ]
      (letI := T; letI := V; Derivation ℝ C ℝ) := by
  subst T
  subst V
  exact LinearEquiv.refl ℝ _

private theorem derivationCongrAlgebras_apply {C : Type} [CommRing C] {S T : Algebra ℝ C}
    {U V : Algebra C ℝ} (h : S = T) (h' : U = V)
    (d : letI := S; letI := U; Derivation ℝ C ℝ) (a : C) :
    (derivationCongrAlgebras h h' d) a = d a := by
  subst T
  subst V
  rfl

/-- The real tangent space at the identity identifies linearly with the
derivations of the coordinate algebra into the counit. -/
def realPointTangentCounitDerivationEquiv : TangentSpace I p ≃ₗ[ℝ] Derivation ℝ A ℝ :=
  (realPointTangentDerivationEquiv G).trans (derivationCongrAlgebras
    (coordinateAlgebra_eq_evaluationAlgebra (.of ℝ) G).symm
    (realPointCounitAlgebra_eq_evaluation G).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem realPointTangentCounitDerivationEquiv_apply (v : TangentSpace I p) (a : A) :
    realPointTangentCounitDerivationEquiv G v a =
      mvfderiv I (fun q ↦ realPointsEvaluation G q a) p v := by
  exact (derivationCongrAlgebras_apply
    (coordinateAlgebra_eq_evaluationAlgebra (.of ℝ) G).symm
    (realPointCounitAlgebra_eq_evaluation G).symm
    (realPointTangentDerivationEquiv G v) a).trans (realPointTangentDerivationEquiv_apply G v a)

set_option backward.isDefEq.respectTransparency false in
private theorem mvfderiv_regular_invariant (v : GroupLieAlgebra I (points ℝ G ℝ))
    (g : points ℝ G ℝ) (a : A) :
    mvfderiv I (fun q ↦ realPointsEvaluation G q a) g (mulInvariantVectorField v g) =
      realPointsEvaluation G g
        (extendIdentityDerivation ℝ A (realPointTangentCounitDerivationEquiv G v) a) := by
  let R := CommRingCat.of ℝ
  let b := coordinateLeftTranslation R G g a
  have hEval (q : points ℝ G ℝ) (c : A) :
      coordinatePointEvaluation R G q c = realPointsEvaluation G q c :=
    coordinatePointEvaluation_apply R G q c
  have hb : (fun q ↦ realPointsEvaluation G q b) = fun q ↦ realPointsEvaluation G (g * q) a := by
    funext q
    rw [← hEval, ← hEval]
    exact coordinateLeftTranslation_evaluation R G g q a
  have hevalDiff : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun q ↦ realPointsEvaluation G q a) g :=
    (contMDiff_realPointsEvaluation G a).contMDiffAt.mdifferentiableAt (by simp)
  have hleft : ContMDiff I I ∞ (fun q : points ℝ G ℝ ↦ g * q) :=
    contMDiff_mul_left (n := ∞) (a := g)
  have hchain := mfderiv_comp_apply_of_eq p hevalDiff (hleft.mdifferentiableAt (by simp))
    (mul_one g) v
  calc
    _ = mvfderiv I (fun q ↦ realPointsEvaluation G (g * q) a) p v := hchain.symm
    _ = mvfderiv I (fun q ↦ realPointsEvaluation G q b) p v := by rw [← hb]
    _ = realPointTangentCounitDerivationEquiv G v b :=
      (realPointTangentCounitDerivationEquiv_apply G v b).symm
    _ = _ := by
      rw [← hEval, extendIdentityDerivation_apply]
      exact coordinateLeftTranslation_directional R G g
        (realPointTangentCounitDerivationEquiv G v).toLinearMap a

local instance realPointIdentityDerivationLieRing : LieRing (Derivation ℝ A ℝ) :=
  (identityDerivationEquivLeftInvariant ℝ A).toAddEquiv.lieRing
local instance realPointIdentityDerivationLieAlgebra : LieAlgebra ℝ (Derivation ℝ A ℝ) :=
  (identityDerivationEquivLeftInvariant ℝ A).lieAlgebra

private theorem realPointTangentCounitDerivationEquiv_map_lie
    (v w : GroupLieAlgebra I (points ℝ G ℝ)) :
    realPointTangentCounitDerivationEquiv G ⁅v, w⁆ =
      ⁅realPointTangentCounitDerivationEquiv G v, realPointTangentCounitDerivationEquiv G w⁆ := by
  apply Derivation.ext
  intro a
  rw [identityDerivation_lie_apply]
  simp only [realPointTangentCounitDerivationEquiv_apply G, GroupLieAlgebra.bracket_def]
  rw [mvfderiv_mlieBracket (contMDiff_realPointsEvaluation G a).contMDiffAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
    (mdifferentiableAt_mulInvariantVectorField v)
    (mdifferentiableAt_mulInvariantVectorField w)]
  rw [funext (fun g ↦ mvfderiv_regular_invariant G w g a),
    funext (fun g ↦ mvfderiv_regular_invariant G v g a)]
  rw [mulInvariantVectorField_one, mulInvariantVectorField_one]

/-- The tangent Lie algebra of the original real-point group is the algebraic
tangent Lie algebra, with its bracket induced by invariant derivations. -/
def realPointTangentLieEquiv :
    GroupLieAlgebra I (points ℝ G ℝ) ≃ₗ⁅ℝ⁆ Derivation ℝ A ℝ :=
  { realPointTangentCounitDerivationEquiv G with
    map_lie' := fun {v w} ↦ realPointTangentCounitDerivationEquiv_map_lie G v w }

/-- The Lie equivalence sends a tangent vector to differentiation of regular evaluation. -/
theorem realPointTangentLieEquiv_apply (v : GroupLieAlgebra I (points ℝ G ℝ)) (a : A) :
    realPointTangentLieEquiv G v a =
      mvfderiv I (fun q ↦ realPointsEvaluation G q a) p v :=
  realPointTangentCounitDerivationEquiv_apply G v a

end RealPointLieComparison

variable {H : Scheme} [H.Over (Spec (.of ℝ))] [GrpObj (Scheme.asOver H (Spec (.of ℝ)))]
  [IsAffine H] [Smooth (H ↘ Spec (.of ℝ))]

local instance tangentTargetRealPointsTopology : TopologicalSpace (points ℝ H ℝ) :=
  realPointsTopology H
local instance tangentTargetRealPointsChartedSpace :
    ChartedSpace (Fin (realPointsDimension H) → ℝ) (points ℝ H ℝ) :=
  realPointsChartedSpace H

/-- Taking the point over the dual numbers commutes with the manifold differential
of an algebraic group homomorphism. -/
theorem realPointTangent_natural (f : G ⟶ H) [f.IsOver (Spec (.of ℝ))]
    [IsMonHom (f.asOver (Spec (.of ℝ)))] (p : points ℝ G ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) p) :
    (realPointTangent H (realPointsMap f p)
      (mfderiv 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) 𝓘(ℝ, Fin (realPointsDimension H) → ℝ)
        (realPointsMap f) p v)).val = (realPointTangent G p v).val ≫ f.asOver (Spec (.of ℝ)) := by
  apply (pointAlgHomEquiv (R := DualNumber ℝ) H).injective
  apply AlgHom.ext
  intro a
  change pointAlgHom H (realPointTangent H _ _).val a =
    pointAlgHom H ((realPointTangent G p v).val ≫ f.asOver (Spec (.of ℝ))) a
  rw [pointAlgHom_realPointTangent, pointAlgHom_postcomp, pointAlgHom_realPointTangent]
  apply TrivSqZeroExt.ext
  · exact realPointsEvaluation_map f p a
  · have hg' := (contMDiff_realPointsEvaluation H a).contMDiffAt (x := realPointsMap f p)
    have hg := hg'.mdifferentiableAt (by simp)
    have hf := ((contMDiff_realPointsMap G f).contMDiffAt (x := p)).mdifferentiableAt (by simp)
    change mvfderiv _ (fun q ↦ realPointsEvaluation H q a) (realPointsMap f p)
      (mfderiv _ _ (realPointsMap f) p v) =
      mvfderiv _ (fun q ↦ realPointsEvaluation G q (f.appTop a)) p v
    rw [← mvfderiv_comp_apply p hg hf]
    simp only [Function.comp_def, realPointsEvaluation_map]

set_option backward.isDefEq.respectTransparency false in
/-- The real-point Lie comparison commutes with the differential of an algebraic homomorphism. -/
theorem realPointTangentLieEquiv_natural (f : G ⟶ H) [f.IsOver (Spec (.of ℝ))]
    [IsMonHom (f.asOver (Spec (.of ℝ)))]
    (v : GroupLieAlgebra 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) (points ℝ G ℝ))
    (a : Γ(H, ⊤)) :
    realPointTangentLieEquiv H (mfderiv 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
        𝓘(ℝ, Fin (realPointsDimension H) → ℝ) (realPointsMap f) (1 : points ℝ G ℝ) v) a =
      realPointTangentLieEquiv G v (f.appTop a) := by
  refine (realPointTangentLieEquiv_apply H _ a).trans ?_
  refine Eq.trans ?_ (realPointTangentLieEquiv_apply G v (f.appTop a)).symm
  have h₁ : realPointsMap f (1 : points ℝ G ℝ) = 1 :=
    MonObj.one_comp (f.asOver (Spec (.of ℝ)))
  have hg := (contMDiff_realPointsEvaluation H a).mdifferentiableAt
    (x := (1 : points ℝ H ℝ)) (by simp)
  have hf := (contMDiff_realPointsMap G f).mdifferentiableAt
    (x := (1 : points ℝ G ℝ)) (by simp)
  have h := mfderiv_comp_apply_of_eq (1 : points ℝ G ℝ) hg hf h₁ v
  change mvfderiv 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
      (fun q ↦ realPointsEvaluation H (realPointsMap f q) a) (1 : points ℝ G ℝ) v =
    mvfderiv 𝓘(ℝ, Fin (realPointsDimension H) → ℝ) (fun q ↦ realPointsEvaluation H q a)
      (1 : points ℝ H ℝ) _ at h
  have he : (fun q ↦ realPointsEvaluation H (realPointsMap f q) a) =
      fun q ↦ realPointsEvaluation G q (f.appTop a) :=
    funext fun q ↦ realPointsEvaluation_map f q a
  rw [he] at h
  exact h.symm

/-- For a closed immersion, the differential of the original map on real points
is injective at the identity. -/
theorem injective_mfderiv_realPointsMap_one (f : G ⟶ H) [f.IsOver (Spec (.of ℝ))]
    [IsMonHom (f.asOver (Spec (.of ℝ)))] [IsClosedImmersion f] :
    Function.Injective (mfderiv 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
      𝓘(ℝ, Fin (realPointsDimension H) → ℝ) (realPointsMap f) (1 : points ℝ G ℝ)) := by
  intro u v huv
  have h := congrArg (fun w ↦ (realPointTangent H (realPointsMap f 1) w).val) huv
  rw [realPointTangent_natural G f 1 u, realPointTangent_natural G f 1 v] at h
  apply injective_realPointTangent_one G
  apply Subtype.ext
  apply Over.OverMorphism.ext
  exact (cancel_mono f).mp (congrArg Over.Hom.left h)

/-- A closed immersion of smooth affine real groups induces a smooth closed embedding
on their original real points.

Blueprint: unitary_shimura.real_points_smooth_closed_embedding
-/
theorem realPointsMap_smoothClosedEmbedding (f : G ⟶ H) [f.IsOver (Spec (.of ℝ))]
    [IsMonHom (f.asOver (Spec (.of ℝ)))] [IsClosedImmersion f] :
    Topology.IsClosedEmbedding (realPointsMap f) ∧
      ContMDiff 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
        𝓘(ℝ, Fin (realPointsDimension H) → ℝ) ∞ (realPointsMap f) ∧
      ∀ x : points ℝ G ℝ, Function.Injective (mfderiv
        𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
        𝓘(ℝ, Fin (realPointsDimension H) → ℝ) (realPointsMap f) x) := by
  let := realPoints_lieGroup G
  let := realPoints_lieGroup H
  let V := Fin (realPointsDimension G) → ℝ
  let W := Fin (realPointsDimension H) → ℝ
  let I := 𝓘(ℝ, V)
  let J := 𝓘(ℝ, W)
  let φ := realPointsMap f
  have hφ : ContMDiff I J ∞ φ := contMDiff_realPointsMap G f
  have hf : IsClosedImmersion (f.asOver (Spec (.of ℝ))).left := ‹IsClosedImmersion f›
  refine ⟨isClosedEmbedding_realPoints_closedImmersion (f.asOver (Spec (.of ℝ))), hφ, ?_⟩
  intro x u v huv
  let τ : points ℝ G ℝ ≃ₘ^∞⟮I, I⟯ points ℝ G ℝ :=
    { toEquiv := Equiv.mulLeft x⁻¹
      contMDiff_toFun := contMDiff_const.mul contMDiff_id
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }
  let σ (y : points ℝ H ℝ) := (φ x)⁻¹ * y
  have hσ : ContMDiff J J ∞ σ := contMDiff_const.mul contMDiff_id
  have hτx : τ x = 1 := inv_mul_cancel x
  have hcomm : (φ : points ℝ G ℝ → points ℝ H ℝ) ∘ τ = σ ∘ φ := by
    funext y
    change φ (x⁻¹ * y) = (φ x)⁻¹ * φ y
    rw [map_mul, map_inv]
  have hd (w : TangentSpace I x) : @Eq W
      (mfderiv I J φ 1 (mfderiv I I τ x w))
      (mfderiv J J σ (φ x) (mfderiv I J φ x w)) := by
    have hleft := mfderiv_comp_apply_of_eq x
      (hφ.mdifferentiableAt (x := 1) (by simp))
      (τ.contMDiff.mdifferentiableAt (x := x) (by simp)) hτx w
    have hright := mfderiv_comp_apply x (hσ.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp)) w
    have hm := congrArg (fun q : points ℝ G ℝ → points ℝ H ℝ ↦
      (mfderiv I J q x w : W)) hcomm
    exact hleft.symm.trans (hm.trans hright)
  apply (τ.mfderivToContinuousLinearEquiv (by simp) x).injective
  apply injective_mfderiv_realPointsMap_one G f
  exact (hd u).trans ((congrArg (fun w ↦ mfderiv J J σ (φ x) w) huv).trans (hd v).symm)

end RealPointTangent

end Langlands.RealCoveringGroups
