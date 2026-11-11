import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothOneParameterSubgroups
import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LieGroups.HomomorphismLieAlgebra
import LieGroups.LinearLieAlgebra
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# The algebraic adjoint action on the real-point tangent Lie algebra

Conjugation by a real point is given by the original algebraic group law. Its
differential agrees with the smooth adjoint action under the natural
real-point Lie comparison. Differentiating algebraic torus weights gives the
corresponding Lie brackets and weight decomposition. The home entry is
`unitary_shimura.algebraic_cartan_lie_comparison`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj MonoidalCategory Manifold ContDiff

namespace Langlands.RealCoveringGroups

section RealPoints

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

@[simp] private theorem comp_realBaseStructureMap_general {Y Z : Over (Spec R)} (f : Y ⟶ Z) :
    f ≫ realBaseStructureMap Z = realBaseStructureMap Y :=
  Over.OverMorphism.ext (Over.w f)

@[simp] private theorem realBaseStructureMap_self : realBaseStructureMap S = 𝟙 S := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (algebraMap ℝ ℝ)) = 𝟙 _
  simp

variable (G : Scheme) [G.Over (Spec R)] [GrpObj (G.asOver (Spec R))]

local notation "H" => Scheme.asOver G (Spec R)

/-- The original algebraic conjugation morphism with its first argument fixed
at the given real point.

Deliberately unmarked: this is an auxiliary morphism in the adjoint comparison. -/
def conjugationByRealPoint (g : points ℝ G ℝ) : H ⟶ H :=
  lift (realBaseStructureMap H ≫ g) (𝟙 H) ≫ GrpObj.conj H

/-- Conjugation acts on a test-scheme point by the base change of the given real point. -/
theorem comp_conjugationByRealPoint (g : points ℝ G ℝ) {Y : Over (Spec R)}
    (f : Y ⟶ H) : f ≫ conjugationByRealPoint G g =
      (realBaseStructureMap Y ≫ g) * f * (realBaseStructureMap Y ≫ g)⁻¹ := by
  rw [conjugationByRealPoint, ← Category.assoc, comp_lift, Category.comp_id,
    GrpObj.lift_conj_eq_mul_mul_inv, ← Category.assoc, comp_realBaseStructureMap_general]

instance conjugationByRealPoint_isMonHom (g : points ℝ G ℝ) :
    IsMonHom (conjugationByRealPoint G g) where
  one_hom := by
    have hη : (1 : 𝟙_ (Over (Spec R)) ⟶ H) = η[H] := by
      rw [CategoryTheory.Hom.one_def, toUnit_unit, Category.id_comp]
    rw [← hη, comp_conjugationByRealPoint, mul_one, mul_inv_cancel]
  mul_hom := by
    let x : H ⊗ H ⟶ H := fst H H
    let y : H ⊗ H ⟶ H := snd H H
    let c := conjugationByRealPoint G g
    have hμ : x * y = μ[H] := by
      simp only [x, y, CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
    have hprod : (x ≫ c) * (y ≫ c) = (c ⊗ₘ c) ≫ μ[H] := by
      simp only [x, y, CategoryTheory.Hom.mul_def, lift_fst_comp_snd_comp]
    change μ[H] ≫ c = _
    rw [← hprod, ← hμ]
    change (x * y) ≫ conjugationByRealPoint G g =
      (x ≫ conjugationByRealPoint G g) * (y ≫ conjugationByRealPoint G g)
    simp only [comp_conjugationByRealPoint]
    group

/-- On the original real-point group the algebraic morphism acts by conjugation. -/
theorem realPoint_comp_conjugationByRealPoint (g x : points ℝ G ℝ) :
    x ≫ conjugationByRealPoint G g = MulAut.conj g x := by
  rw [comp_conjugationByRealPoint, realBaseStructureMap_self, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by a real point is an automorphism of the original group
scheme, with inverse given by conjugation by the inverse point.

Deliberately unmarked: this is the auxiliary conjugation isomorphism. -/
def conjugationIsoByRealPoint (g : points ℝ G ℝ) : Grp.mk H ≅ Grp.mk H := by
  have hid (a : points ℝ G ℝ) :
      conjugationByRealPoint G a ≫ conjugationByRealPoint G a⁻¹ = 𝟙 H := by
    have ha := comp_conjugationByRealPoint G a (𝟙 H)
    rw [Category.id_comp] at ha
    rw [comp_conjugationByRealPoint, ha, GrpObj.comp_inv]
    group
  refine ⟨Grp.homMk (conjugationByRealPoint G g),
    Grp.homMk (conjugationByRealPoint G g⁻¹), ?_, ?_⟩
  · exact Grp.hom_ext _ _ (hid g)
  · apply Grp.hom_ext
    change conjugationByRealPoint G g⁻¹ ≫ conjugationByRealPoint G g = 𝟙 H
    simpa only [inv_inv] using hid g⁻¹

variable [IsAffine G] [Smooth (G ↘ Spec R)]

local instance algebraicAdjointTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G
local instance algebraicAdjointCharts :
    ChartedSpace (Fin (realPointsDimension G) → ℝ) (points ℝ G ℝ) :=
  realPointsChartedSpace G
local notation "I" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The smooth adjoint map corresponds to precomposition with the pullback of
the original algebraic conjugation morphism on tangent derivations. -/
theorem realPointTangentLieEquiv_lieAdjoint (g : points ℝ G ℝ)
    (v : GroupLieAlgebra I (points ℝ G ℝ)) (a : Γ(G, ⊤)) :
    realPointTangentLieEquiv G (LieGroups.lieAdjoint g v) a =
      realPointTangentLieEquiv G v ((conjugationByRealPoint G g).left.appTop a) := by
  let c : G ⟶ G := (conjugationByRealPoint G g).left
  let : c.IsOver (Spec R) := ⟨Over.w (conjugationByRealPoint G g)⟩
  let : IsMonHom (c.asOver (Spec R)) := by
    change IsMonHom (conjugationByRealPoint G g)
    infer_instance
  have hc : (realPointsMap c : points ℝ G ℝ → points ℝ G ℝ) = MulAut.conj g :=
    funext (realPoint_comp_conjugationByRealPoint G g)
  have h := realPointTangentLieEquiv_natural G c v a
  rw [hc] at h
  exact h

end RealPoints

section DifferentiateWeight

attribute [local instance] LieRing.ofAssociativeRing

local instance adjointWeightMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
private theorem mvfderiv_mul_algebra_apply
    {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedRing B] [NormedAlgebra ℝ B]
    {x : M} {f g : M → B}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, B) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, B) g x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun t ↦ f t * g t) x v =
      f x * mvfderiv 𝓘(ℝ, E) g x v + mvfderiv 𝓘(ℝ, E) f x v * g x := by
  have h := (hf.hasMFDerivAt.mul' hg.hasMFDerivAt).mfderiv
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (f * g) x v = _
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A scalar adjoint identity differentiates to the corresponding bracket
identity when the ambient Lie group has a faithful smooth linear representation. -/
theorem lieBracket_differential_eq_smul_of_adjoint_weight
    {T G E F B : Type*} [Group T] [TopologicalSpace T] [Group G] [TopologicalSpace G]
    [T2Space G] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E T]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [ChartedSpace F G]
    [LieGroup 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, F) ∞ G]
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (r : G →* Bˣ) (hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ r) (hri : Function.Injective r)
    (j : T →* G) (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ j)
    (χ : T → ℝ) (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ)
    (X : GroupLieAlgebra 𝓘(ℝ, F) G)
    (hweight : ∀ t, LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (j t) X = χ t • X)
    (v : GroupLieAlgebra 𝓘(ℝ, E) T) :
    ⁅LieGroups.homLieDifferential (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) j v, X⁆ =
      mvfderiv 𝓘(ℝ, E) χ (1 : T) v • X := by
  let IT := 𝓘(ℝ, E)
  let IG := 𝓘(ℝ, F)
  let JB := 𝓘(ℝ, B)
  let e := LieGroups.unitsLieAlgebraEquiv (A := B)
  let φ := e.toLieHom.comp (LieGroups.homLieHom r hr)
  let : Finite r.ker := by
    rw [r.ker_eq_bot_iff.mpr hri]
    infer_instance
  have hφ : Function.Injective φ :=
    e.injective.comp (injective_mfderiv_of_finite_ker r hr)
  let q := r.comp j
  have hq : ContMDiff IT JB ∞ q := hr.comp hj
  let f : T → B := fun t ↦ (q t : B)
  let fInv : T → B := f ∘ Inv.inv
  let D := mvfderiv IT f (1 : T)
  let dj := LieGroups.homLieDifferential (I := IT) (J := IG) j
  have hval : ContMDiff JB JB ∞ (Units.val : Bˣ → B) := Units.contMDiff_val
  have hf : ContMDiff IT JB ∞ f := hval.comp hq
  have hfInv : ContMDiff IT JB ∞ fInv := hf.comp (contMDiff_inv IT ∞)
  have hf₁ : f 1 = 1 := congrArg (Units.val : Bˣ → B) q.map_one
  have hfi₁ : fInv 1 = 1 := by simp [fInv, hf₁]
  have hD : D v = φ (dj v) := by
    have h := mfderiv_comp_apply_of_eq (1 : T)
      (hval.mdifferentiableAt (x := (1 : Bˣ)) (by simp))
      (hq.mdifferentiableAt (x := (1 : T)) (by simp)) q.map_one v
    rw [← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val] at h
    change D v = e (LieGroups.homLieDifferential q v) at h
    rw [show q = r.comp j from rfl, LieGroups.homLieDifferential_comp j r hj hr] at h
    exact h
  have hDInv : mvfderiv IT fInv (1 : T) v = -(D v) := by
    have h := mfderiv_comp_apply_of_eq (1 : T)
      (hf.mdifferentiableAt (x := (1 : T)) (by simp))
      ((contMDiff_inv IT ∞).mdifferentiableAt (x := (1 : T)) (by simp)) inv_one v
    rw [GroupLieAlgebra.mfderiv_inv_one_apply, map_neg] at h
    exact h
  have hconj : (fun t ↦ f t * φ X * fInv t) = fun t ↦ χ t • φ X := by
    funext t
    have h := congrArg (fun w : GroupLieAlgebra JB Bˣ ↦ e w)
      (LieGroups.homLieDifferential_adjoint r hr (j t) X)
    change φ (LieGroups.lieAdjoint (I := IG) (j t) X) =
      e (LieGroups.lieAdjoint (I := JB) (r (j t)) (LieGroups.homLieDifferential r X)) at h
    rw [unitsLieAlgebraEquiv_lieAdjoint] at h
    change φ (LieGroups.lieAdjoint (I := IG) (j t) X) = f t * φ X * (↑((q t)⁻¹) : B) at h
    rw [hweight, map_smul] at h
    change f t * φ X * (↑(q t⁻¹) : B) = _
    rw [map_inv]
    exact h.symm
  have hleft : mvfderiv IT (fun t ↦ f t * φ X * fInv t) (1 : T) v =
      D v * φ X - φ X * D v := by
    have hfd := hf.mdifferentiableAt (x := (1 : T)) (by simp)
    have hfid := hfInv.mdifferentiableAt (x := (1 : T)) (by simp)
    have hcd : MDifferentiableAt IT JB (fun _ : T ↦ φ X) (1 : T) := mdifferentiableAt_const
    have hfc : MDifferentiableAt IT JB (fun t : T ↦ f t * φ X) (1 : T) := hfd.mul hcd
    have hinner : mvfderiv IT (fun t : T ↦ f t * φ X) (1 : T) v = D v * φ X := by
      have h := mvfderiv_mul_algebra_apply hfd hcd v
      change _ = f 1 * mvfderiv IT (fun _ : T ↦ φ X) (1 : T) v + D v * φ X at h
      simpa only [mvfderiv_const, zero_apply, mul_zero, zero_add] using h
    rw [mvfderiv_mul_algebra_apply hfc hfid, hinner, hf₁, hfi₁, hDInv, one_mul,
      mul_neg, mul_one, sub_eq_add_neg, add_comm (-(φ X * D v))]
  have hright : mvfderiv IT (fun t ↦ χ t • φ X) (1 : T) v = mvfderiv IT χ (1 : T) v • φ X := by
    rw [mvfderiv_fun_smul (hχ.mdifferentiableAt (by simp))
      (mdifferentiableAt_const (c := φ X)), mvfderiv_const]
    simp only [smul_zero, zero_add, ContinuousLinearMap.smulRight_apply]
    rfl
  apply hφ
  change φ ⁅dj v, X⁆ = φ (mvfderiv IT χ (1 : T) v • X)
  rw [LieHom.map_lie, Ring.lie_def, ← hD, map_smul]
  exact hleft.symm.trans ((congrArg (fun f' ↦ mvfderiv IT f' (1 : T) v) hconj).trans hright)

section AlgebraicWeight

open scoped Matrix.Norms.Operator

local notation "R" => CommRingCat.of ℝ

local instance adjointWeightPointTopology (Y : Scheme) [Y.Over (Spec R)]
    [GrpObj (Y.asOver (Spec R))] : TopologicalSpace (points ℝ Y ℝ) := realPointsTopology Y
local instance adjointWeightPointChart (Y : Scheme) [Y.Over (Spec R)]
    [GrpObj (Y.asOver (Spec R))] [IsAffine Y] [Smooth (Y ↘ Spec R)] :
    ChartedSpace (Fin (realPointsDimension Y) → ℝ) (points ℝ Y ℝ) := realPointsChartedSpace Y
local instance adjointWeightPointLieGroup (Y : Scheme) [Y.Over (Spec R)]
    [GrpObj (Y.asOver (Spec R))] [IsAffine Y] [Smooth (Y ↘ Spec R)] :
    LieGroup 𝓘(ℝ, Fin (realPointsDimension Y) → ℝ) ∞ (points ℝ Y ℝ) := realPoints_lieGroup Y

variable (G T : Scheme) [G.Over (Spec R)] [IsAlgebraicGroup G (Spec R)] [Smooth (G ↘ Spec R)]
  [T.Over (Spec R)] [GrpObj (T.asOver (Spec R))] [IsAffine T] [Smooth (T ↘ Spec R)]

local instance adjointWeightAmbientAffine : IsAffine G := isAffine_of_isAffineHom (G ↘ Spec R)
local instance adjointWeightAmbientT2 : T2Space (points ℝ G ℝ) := realPoints_t2Space G
local notation "IG" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
local notation "IT" => 𝓘(ℝ, Fin (realPointsDimension T) → ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- Every coefficient of the adjoint action on the original tangent algebra is a
regular function on the original algebraic group. -/
theorem exists_evaluation_lieAdjoint_coefficient
    (X : GroupLieAlgebra IG (points ℝ G ℝ))
    (ℓ : GroupLieAlgebra IG (points ℝ G ℝ) →ₗ[ℝ] ℝ) :
    ∃ b : Γ(G, ⊤), ∀ p : points ℝ G ℝ,
      realPointsEvaluation G p b = ℓ (LieGroups.lieAdjoint p X) := by
  classical
  obtain ⟨n, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let r : points ℝ G ℝ →* Mˣ := generalLinearRealPointHom G n f
  let : IsClosedImmersion f.hom.hom.left := hf
  have hri : Function.Injective r := injective_generalLinearRealPointHom G n f
  have hr : ContMDiff IG 𝓘(ℝ, M) ∞ r := TauCeti.Lie.contMDiff_of_continuous_monoidHom r
    (continuous_generalLinearRealPointHom G n f)
  let φ := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom r hr)
  let : Finite r.ker := by
    rw [r.ker_eq_bot_iff.mpr hri]
    infer_instance
  have hφ : Function.Injective φ := (LieGroups.unitsLieAlgebraEquiv (A := M)).injective.comp
    (injective_mfderiv_of_finite_ker r hr)
  obtain ⟨L, hL⟩ := φ.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
  let ψ := ℓ.comp L
  have hψ (Y : M) : ψ Y = ∑ i, ∑ j, Y i j * ψ (Matrix.single i j 1) := by
    have hs (i j) : Matrix.single i j (Y i j) = Y i j • Matrix.single i j (1 : ℝ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    calc
      ψ Y = ψ (∑ i, ∑ j, Matrix.single i j (Y i j)) := congrArg ψ (Matrix.matrix_eq_sum_single Y)
      _ = _ := by simp only [hs, map_sum, map_smul, smul_eq_mul]
  choose a ha using exists_evaluation_generalLinearRealPointHom_entry G n f
  let A : Matrix (Fin n) (Fin n) Γ(G, ⊤) := Matrix.of a
  let invG : G.asOver (Spec R) ⟶ G.asOver (Spec R) := GrpObj.inv
  let aInv : Matrix (Fin n) (Fin n) Γ(G, ⊤) := fun i j ↦ invG.left.appTop (a i j)
  let c : ℝ →+* Γ(G, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ (G ↘ Spec R).appTop).hom
  let ev (p : points ℝ G ℝ) : Γ(G, ⊤) →+* ℝ :=
    (Scheme.ΓSpecIso R).hom.hom.comp p.left.appTop.hom
  have hconst (p : points ℝ G ℝ) (x : ℝ) : ev p (c x) = x := by
    have hp : p.left ≫ (G ↘ Spec R) = 𝟙 (Spec R) := by
      rw [show G ↘ Spec R = (G.asOver (Spec R)).hom from rfl, Over.w p]
      simp [specOver]
    have hc : (G ↘ Spec R).appTop ≫ p.left.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, hp, Scheme.Hom.id_appTop]
    change (((G ↘ Spec R).appTop ≫ p.left.appTop) ≫ (Scheme.ΓSpecIso R).hom)
      ((Scheme.ΓSpecIso R).inv x) = x
    rw [hc, Category.id_comp, Iso.inv_hom_id_apply]
  let B : Matrix (Fin n) (Fin n) Γ(G, ⊤) := A * (c.mapMatrix (φ X)) * aInv
  have hB (p : points ℝ G ℝ) : (ev p).mapMatrix B =
      (r p : M) * φ X * (↑((r p)⁻¹) : M) := by
    have ha' : (ev p).mapMatrix A = (r p : M) := Matrix.ext fun i j ↦ ha i j p
    have hc' : (ev p).mapMatrix (c.mapMatrix (φ X)) = φ X :=
      Matrix.ext fun i j ↦ hconst p ((φ X) i j)
    have hi' : (ev p).mapMatrix aInv = (↑((r p)⁻¹) : M) := by
      ext i j
      change realPointsEvaluation G p (invG.left.appTop (a i j)) = _
      rw [← realPointsEvaluation_postcomp (G := G) (H := G) invG]
      change realPointsEvaluation G p⁻¹ (a i j) = _
      rw [ha]
      change (r p⁻¹ : M) i j = _
      rw [map_inv]
    change (ev p).mapMatrix (A * c.mapMatrix (φ X) * aInv) = _
    rw [map_mul, map_mul, ha', hc', hi']
  refine ⟨∑ i, ∑ j, B i j * c (ψ (Matrix.single i j 1)), fun p ↦ ?_⟩
  have had : φ (LieGroups.lieAdjoint p X) = (ev p).mapMatrix B := by
    rw [hB]
    have h := congrArg (LieGroups.unitsLieAlgebraEquiv (A := M))
      (LieGroups.homLieDifferential_adjoint r hr p X)
    rw [unitsLieAlgebraEquiv_lieAdjoint] at h
    exact h
  change ev p _ = _
  have hrecover : L (φ (LieGroups.lieAdjoint p X)) = LieGroups.lieAdjoint p X :=
    LinearMap.congr_fun hL (LieGroups.lieAdjoint p X)
  rw [← hrecover]
  change ev p _ = ψ (φ (LieGroups.lieAdjoint p X))
  rw [had, hψ]
  simp only [map_sum, map_mul, hconst, RingHom.mapMatrix_apply, Matrix.map_apply]

set_option backward.isDefEq.respectTransparency false in
/-- An algebraic adjoint weight, evaluated on real points, differentiates to
the corresponding ordinary Lie weight on the original tangent Lie algebra. -/
theorem lieBracket_eq_differentiated_algebraic_weight
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))]
    (b : Γ(T, ⊤)) (X : GroupLieAlgebra IG (points ℝ G ℝ))
    (hweight : ∀ (t : points ℝ T ℝ) (a : Γ(G, ⊤)),
      realPointTangentLieEquiv G X ((conjugationByRealPoint G (realPointsMap j t)).left.appTop a) =
        realPointsEvaluation T t b * realPointTangentLieEquiv G X a)
    (v : GroupLieAlgebra IT (points ℝ T ℝ)) :
    ⁅LieGroups.homLieDifferential (I := IT) (J := IG) (realPointsMap j) v, X⁆ =
      mvfderiv IT (fun t ↦ realPointsEvaluation T t b) (1 : points ℝ T ℝ) v • X := by
  have hAd (t : points ℝ T ℝ) : LieGroups.lieAdjoint (I := IG) (realPointsMap j t) X =
      realPointsEvaluation T t b • X := by
    let := realPointLieCoordinateBialgebra G
    let := realPointLieCoordinateAlgebra G
    let := realPointLieCounitAlgebra G
    let := realPointIdentityDerivationLieRing G
    let := realPointIdentityDerivationLieAlgebra G
    let e := (realPointTangentLieEquiv G).toLinearEquiv
    apply e.injective
    apply Derivation.ext
    intro a
    change realPointTangentLieEquiv G (LieGroups.lieAdjoint (I := IG) (realPointsMap j t) X) a =
      realPointTangentLieEquiv G (realPointsEvaluation T t b • X) a
    rw [realPointTangentLieEquiv_lieAdjoint G]
    refine (hweight t a).trans ?_
    exact (congrArg (fun d ↦ d a) (e.map_smul (realPointsEvaluation T t b) X)).symm
  obtain ⟨n, r, hri, hrc⟩ := exists_faithful_continuous_matrixRepresentation G
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  have hr : ContMDiff IG 𝓘(ℝ, M) ∞ r :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom r hrc
  exact lieBracket_differential_eq_smul_of_adjoint_weight r hr hri (realPointsMap j)
    (contMDiff_realPointsMap T j) (fun t ↦ realPointsEvaluation T t b)
    (contMDiff_realPointsEvaluation T b) X hAd v

set_option backward.isDefEq.respectTransparency false in
/-- The original split torus acts on the original tangent Lie algebra with a
spanning family of adjoint weight vectors for its algebraic characters.
The same vectors satisfy the ordinary Lie weight equations after differentiation. -/
theorem exists_character_adjoint_weight_sum
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (X : GroupLieAlgebra IG (points ℝ G ℝ)) :
    ∃ (n : ℕ) (χ : Fin n → Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
      (w : Fin n → GroupLieAlgebra IG (points ℝ G ℝ)), X = ∑ i, w i ∧
      ∀ i, (∀ t : points ℝ T ℝ, LieGroups.lieAdjoint (realPointsMap j t) (w i) =
          (characterRealUnit (χ i) t : ℝ) • w i) ∧
        ∀ v : GroupLieAlgebra IT (points ℝ T ℝ),
          ⁅LieGroups.homLieDifferential (I := IT) (J := IG) (realPointsMap j) v, w i⁆ =
            mvfderiv IT (fun t ↦ (characterRealUnit (χ i) t : ℝ))
              (1 : points ℝ T ℝ) v • w i := by
  let V := GroupLieAlgebra IG (points ℝ G ℝ)
  let : FiniteDimensional ℝ V := by
    change FiniteDimensional ℝ (Fin (realPointsDimension G) → ℝ)
    infer_instance
  let r : points ℝ T ℝ →* Module.End ℝ V :=
    { toFun := fun t ↦ (LieGroups.lieAdjoint (realPointsMap j t)).toLinearMap
      map_one' := by
        ext v
        change LieGroups.lieAdjoint (realPointsMap j 1) v = v
        simp only [map_one, LieGroups.lieAdjoint_one, ContinuousLinearMap.id_apply]
      map_mul' := fun t u ↦ by
        ext v
        change LieGroups.lieAdjoint (realPointsMap j (t * u)) v =
          LieGroups.lieAdjoint (realPointsMap j t) (LieGroups.lieAdjoint (realPointsMap j u) v)
        simp only [map_mul, LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply] }
  have hreg (ℓ : V →ₗ[ℝ] ℝ) : ∃ b : Γ(T, ⊤), ∀ t : points ℝ T ℝ,
      realPointsEvaluation T t b = ℓ (r t X) := by
    obtain ⟨b, hb⟩ := exists_evaluation_lieAdjoint_coefficient G X ℓ
    refine ⟨j.appTop b, fun t ↦ ?_⟩
    exact (realPointsEvaluation_map j t b).symm.trans (hb (realPointsMap j t))
  obtain ⟨n, χ, w, hx, hw⟩ := Langlands.Tori.exists_character_weight_sum
    (Grp.mk (T.asOver (Spec R))) hT r X hreg
  obtain ⟨m, ρ, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G
  let B := Matrix (Fin m) (Fin m) ℝ
  let : CompleteSpace B := FiniteDimensional.complete ℝ B
  have hρ : ContMDiff IG 𝓘(ℝ, B) ∞ ρ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  refine ⟨n, χ, w, hx, fun i ↦ ?_⟩
  simp only [characterRealUnit_val]
  let b := Langlands.Tori.characterCoordinate R (χ i)
  exact ⟨hw i, fun v ↦ lieBracket_differential_eq_smul_of_adjoint_weight ρ hρ hρi
    (realPointsMap j) (contMDiff_realPointsMap T j) (fun t ↦ realPointsEvaluation T t b)
    (contMDiff_realPointsEvaluation T b) (w i) (hw i) v⟩

/-- The original split torus acts on the original tangent Lie algebra with a
spanning family of adjoint weight vectors with regular lattice monomial weights.
The same vectors satisfy the ordinary Lie weight equations after differentiation. -/
theorem exists_algebraic_adjoint_weight_sum
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (X : GroupLieAlgebra IG (points ℝ G ℝ)) :
    ∃ (n : ℕ) (b : Fin n → Γ(T, ⊤))
      (w : Fin n → GroupLieAlgebra IG (points ℝ G ℝ)), X = ∑ i, w i ∧
      ∀ i, (∀ t : points ℝ T ℝ, LieGroups.lieAdjoint (realPointsMap j t) (w i) =
          realPointsEvaluation T t (b i) • w i) ∧
        ∀ v : GroupLieAlgebra IT (points ℝ T ℝ),
          ⁅LieGroups.homLieDifferential (I := IT) (J := IG) (realPointsMap j) v, w i⁆ =
            mvfderiv IT (fun t ↦ realPointsEvaluation T t (b i)) (1 : points ℝ T ℝ) v • w i := by
  obtain ⟨n, χ, w, hx, hw⟩ := exists_character_adjoint_weight_sum G T j hT X
  simp only [characterRealUnit_val] at hw
  exact ⟨n, fun i ↦ Langlands.Tori.characterCoordinate R (χ i), w, hx, hw⟩

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint eigenspace of each algebraic character on the original split
real torus is exactly the ordinary Lie weight space for its differential. -/
theorem lieAdjoint_weight_iff_lieBracket_weight
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
    (X : GroupLieAlgebra IG (points ℝ G ℝ)) :
    (∀ t : points ℝ T ℝ, LieGroups.lieAdjoint (realPointsMap j t) X =
      (characterRealUnit χ t : ℝ) • X) ↔
    ∀ v : GroupLieAlgebra IT (points ℝ T ℝ),
      ⁅LieGroups.homLieDifferential (I := IT) (J := IG) (realPointsMap j) v, X⁆ =
        mvfderiv IT (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : points ℝ T ℝ) v • X := by
  let V := GroupLieAlgebra IG (points ℝ G ℝ)
  let U := GroupLieAlgebra IT (points ℝ T ℝ)
  let A := Grp.mk (T.asOver (Spec R))
  let Ξ := Langlands.Tori.CharacterGroup R A
  let dj := LieGroups.homLieDifferential (I := IT) (J := IG) (realPointsMap j)
  let B (v : U) : Module.End ℝ V := LieModule.toEnd ℝ V V (dj v)
  let c (ξ : Ξ) (t : points ℝ T ℝ) : ℝ := characterRealUnit ξ t
  let d (ξ : Ξ) := mvfderiv IT (c ξ) (1 : points ℝ T ℝ)
  let P (ξ : Ξ) : Submodule ℝ V := ⨅ t : points ℝ T ℝ,
    Module.End.eigenspace (LieGroups.lieAdjoint (realPointsMap j t)).toLinearMap (c ξ t)
  let Q (ξ : Ξ) : Submodule ℝ V := ⨅ v : U, Module.End.eigenspace (B v) (d ξ v)
  have hP (ξ : Ξ) (Y : V) : Y ∈ P ξ ↔ ∀ t : points ℝ T ℝ,
      LieGroups.lieAdjoint (realPointsMap j t) Y = c ξ t • Y := by
    simp only [P, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]; rfl
  have hQ (ξ : Ξ) (Y : V) : Y ∈ Q ξ ↔ ∀ v : U, ⁅dj v, Y⁆ = d ξ v • Y := by
    simp only [Q, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]; rfl
  have htop : ⨆ ξ, P ξ = ⊤ := by
    apply top_unique
    intro Y _
    obtain ⟨n, ψ, w, hY, hw⟩ := exists_character_adjoint_weight_sum G T j hT Y
    rw [hY]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem (ψ i) ((hP _ _).2 (hw i).1)
  have hd : Function.Injective (fun ξ : Ξ ↦ fun v : U ↦ d ξ v) := by
    intro ξ ψ h
    let : IsAffine A.X.left := inferInstanceAs (IsAffine T)
    let : Smooth (A.X.left ↘ Spec R) := inferInstanceAs (Smooth (T ↘ Spec R))
    exact characterRealValue_mvfderiv_injective A hT (ContinuousLinearMap.ext (congrFun h))
  have hind : iSupIndep Q :=
    (iSupIndep.iInf (fun v : U ↦ (B v).eigenspace) fun v ↦ (B v).eigenspaces_iSupIndep).comp hd
  obtain ⟨n, ρ, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  have hρ : ContMDiff IG 𝓘(ℝ, M) ∞ ρ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  have hle : P ≤ Q := by
    intro ξ Y hY
    apply (hQ ξ Y).2
    intro v
    have hs : ContMDiff IT 𝓘(ℝ, ℝ) ∞ (c ξ) := by
      simp only [c, characterRealUnit_val]
      exact contMDiff_realPointsEvaluation T (Langlands.Tori.characterCoordinate R ξ)
    exact lieBracket_differential_eq_smul_of_adjoint_weight ρ hρ hρi (realPointsMap j)
      (contMDiff_realPointsMap T j) (c ξ) hs Y ((hP ξ Y).1 hY) v
  have heq : P = Q := (hind.le_iff_eq_of_iSup_eq_top htop).1 hle
  exact (hP χ X).symm.trans ((congrArg (fun M ↦ X ∈ M χ) heq).to_iff.trans (hQ χ X))

end AlgebraicWeight

end DifferentiateWeight

end Langlands.RealCoveringGroups
