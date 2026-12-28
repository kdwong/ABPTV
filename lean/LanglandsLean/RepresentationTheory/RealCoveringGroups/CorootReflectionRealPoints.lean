import LanglandsLean.AlgebraicGroups.Tori.CocharacterSmoothRealPoints
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusCharacters
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusRealPoints
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AlgebraicCorootDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LieGroups.LinearLieAlgebra

/-!
# Differentiating the coroot reflection on the original real points

The torus conjugation identity and the character-coroot pairing are differentiated
on the original real-point groups.
-/

noncomputable section

open scoped ContDiff Manifold CategoryTheory.MonObj
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

section Reflection

variable {E F A G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group A] [TopologicalSpace A] [ChartedSpace E A]
  [Group G] [TopologicalSpace G] [ChartedSpace F G]
  [LieGroup 𝓘(ℝ, F) ∞ G]

/-- For maps taking the identity to the identity, the differential of their
product at the identity is the sum of the differentials. -/
theorem mfderiv_mul_of_eq_one
    (u v : A → G) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) (hu₁ : u 1 = 1) (hv₁ : v 1 = 1)
    (x : TangentSpace 𝓘(ℝ, E) (1 : A)) :
    @Eq F (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun a ↦ u a * v a) (1 : A) x)
      ((fun a b : F ↦ a + b) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u (1 : A) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) v (1 : A) x)) := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  have hud := hu.mdifferentiableAt (x := (1 : A)) (by simp)
  have hvd := hv.mdifferentiableAt (x := (1 : A)) (by simp)
  have hmul : MDifferentiableAt (J.prod J) J (fun p : G × G ↦ p.1 * p.2) (1, 1) :=
    (contMDiff_mul J ∞).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (1 : A) hmul (hud.prodMk hvd)
    (Prod.ext hu₁ hv₁) x
  have hp : @Eq (F × F) (mfderiv I (J.prod J) (fun a ↦ (u a, v a)) (1 : A) x)
      (mfderiv I J u (1 : A) x, mfderiv I J v (1 : A) x) := by
    rw [mfderiv_prodMk hud hvd]
    rfl
  exact h.trans ((congrArg (fun z : F × F ↦
    (mfderiv (J.prod J) J (fun p : G × G ↦ p.1 * p.2) (1, 1) z : F)) hp).trans
      (mfderiv_mul_apply_one (I := J) _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem mfderiv_zpow_unit_one (m : ℤ) :
    @Eq ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝˣ ↦ t ^ m) (1 : ℝˣ) (1 : ℝ)) (m : ℝ) := by
  let I := 𝓘(ℝ, ℝ)
  have hid : @Eq ℝ (mfderiv I I (id : ℝˣ → ℝˣ) (1 : ℝˣ) (1 : ℝ)) 1 := by
    rw [mfderiv_id]
    rfl
  have hn (n : ℕ) : @Eq ℝ (mfderiv I I (fun t : ℝˣ ↦ t ^ n) (1 : ℝˣ) (1 : ℝ)) (n : ℝ) := by
    let d (f : ℝˣ → ℝˣ) : ℝ := mfderiv I I f (1 : ℝˣ) (1 : ℝ)
    induction n with
    | zero =>
      have hzero : d (fun _ : ℝˣ ↦ (1 : ℝˣ)) = 0 := by
        dsimp only [d]
        rw [mfderiv_const]
        rfl
      exact (congrArg d (funext fun t : ℝˣ ↦ pow_zero t)).trans (hzero.trans Nat.cast_zero.symm)
    | succ n ih =>
      have hs : ContMDiff I I ∞ (fun t : ℝˣ ↦ t ^ n) := contMDiff_pow n
      have h := mfderiv_mul_of_eq_one (E := ℝ) (F := ℝ) (A := ℝˣ) (G := ℝˣ)
        (fun t ↦ t ^ n) id hs contMDiff_id (one_pow n) rfl (1 : ℝ)
      rw [ih, hid] at h
      exact (congrArg d (funext fun t : ℝˣ ↦ pow_succ t n)).trans (h.trans (Nat.cast_succ n).symm)
  cases m with
  | ofNat n => simpa only [zpow_natCast, Int.cast_natCast] using! hn n
  | negSucc n =>
    have hs : ContMDiff I I ∞ (fun t : ℝˣ ↦ t ^ (n + 1)) := contMDiff_pow (n + 1)
    have h := mfderiv_comp_apply_of_eq (1 : ℝˣ)
      ((contMDiff_inv I ∞).mdifferentiableAt (x := (1 : ℝˣ)) (by simp))
      (hs.mdifferentiableAt (by simp)) (one_pow (n + 1)) (1 : ℝ)
    have h' := h.trans ((GroupLieAlgebra.mfderiv_inv_one_apply (I := I) _).trans
      (congrArg (fun x : ℝ ↦ -x) (hn (n + 1))))
    simpa only [Function.comp_apply, zpow_negSucc, Int.cast_negSucc, Nat.cast_succ] using! h'

variable [CompleteSpace F]

end Reflection

section Algebraic

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

attribute [local instance] Langlands.AlgebraicGeometry.originalCompactComponentsOver
local instance corootReflectionGroup (A : Grp (Over (Spec R))) : GrpObj (A.X.left.asOver (Spec R)) := A.grp
local instance corootReflectionTopology (A : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ A.X) :=
  realPointsTopology A.X.left

attribute [local instance] Langlands.AlgebraicGeometry.multiplicativeGroup.instGrpObj
attribute [local instance] Langlands.Tori.gmPointGroup

private def gmCoordinate : Γ(Gm R, ⊤) :=
  (Scheme.ΓSpecIso (.of (LaurentPolynomial ℝ))).inv (LaurentPolynomial.T 1)

private theorem isUnit_gmCoordinate : IsUnit gmCoordinate :=
  (show IsUnit (LaurentPolynomial.T 1 : LaurentPolynomial ℝ) from LaurentPolynomial.isUnit_T 1).map
    (Scheme.ΓSpecIso (.of (LaurentPolynomial ℝ))).inv.hom

/-- The real-unit value of an algebraic character is evaluation of the standard
invertible coordinate on the image of the original point. -/
def characterRealUnit {A : Grp (Over (Spec R))} (χ : CharacterGroup R A) (t : S ⟶ A.X) : ℝˣ :=
  (isUnit_gmCoordinate.map
    (((t ≫ χ.hom.hom).left.appTop ≫ (Scheme.ΓSpecIso R).hom).hom)).unit

/-- The scalar value of an algebraic character is evaluation of the pullback
of the invertible coordinate on the original torus. -/
theorem characterRealUnit_val {A : Grp (Over (Spec R))}
    (χ : CharacterGroup R A) (t : S ⟶ A.X) :
    (characterRealUnit χ t : ℝ) =
      realPointsEvaluation A.X.left t (characterCoordinate R χ) := by
  change (characterRealUnit χ t : ℝ) =
    (Scheme.ΓSpecIso R).hom (t.left.appTop (χ.hom.hom.left.appTop gmCoordinate))
  rw [characterRealUnit, IsUnit.unit_spec]
  change (Scheme.ΓSpecIso R).hom ((t ≫ χ.hom.hom).left.appTop gmCoordinate) = _
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original character is smooth as a map into the original real-unit manifold. -/
theorem contMDiff_characterRealUnit (A : Grp (Over (Spec R))) [IsAffine A.X.left]
    [Smooth (A.X.left ↘ Spec R)] (χ : CharacterGroup R A) :
    let : ChartedSpace (Fin (realPointsDimension A.X.left) → ℝ) (S ⟶ A.X) :=
      realPointsChartedSpace A.X.left
    ContMDiff 𝓘(ℝ, Fin (realPointsDimension A.X.left) → ℝ) 𝓘(ℝ, ℝ) ∞
      (characterRealUnit χ) := by
  let : ChartedSpace (Fin (realPointsDimension A.X.left) → ℝ) (S ⟶ A.X) :=
    realPointsChartedSpace A.X.left
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  change ContMDiff _ _ ∞ (fun t : S ⟶ A.X ↦ (characterRealUnit χ t : ℝ))
  simp only [characterRealUnit_val]
  exact contMDiff_realPointsEvaluation A.X.left (χ.hom.hom.left.appTop gmCoordinate)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of an algebraic character gives the real point of the original
multiplicative group corresponding to its value as a real unit. -/
theorem gmRealPoint_characterRealUnit {A : Grp (Over (Spec R))}
    (χ : CharacterGroup R A) (t : S ⟶ A.X) :
    gmRealPoint (characterRealUnit χ t) = t ≫ χ.hom.hom := by
  let : Algebra ℝ Γ((S).left, ⊤) := gammaAlgebra R S
  apply (specRepresentability R (LaurentPolynomial ℝ)).homEquiv.injective
  change homOverToAlgHom R (LaurentPolynomial ℝ) S _ = homOverToAlgHom R (LaurentPolynomial ℝ) S _
  apply (AddMonoidAlgebra.lift ℝ Γ((S).left, ⊤) ℤ).symm.injective
  apply MonoidHom.ext_mint
  rw [AddMonoidAlgebra.lift_symm_apply, AddMonoidAlgebra.lift_symm_apply]
  apply (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective
  change (Scheme.ΓSpecIso R).hom
    ((gmRealPoint (characterRealUnit χ t)).left.appTop gmCoordinate) =
      (Scheme.ΓSpecIso R).hom ((t ≫ χ.hom.hom).left.appTop gmCoordinate)
  have h := (isUnit_gmCoordinate.map
    (((t ≫ χ.hom.hom).left.appTop ≫ (Scheme.ΓSpecIso R).hom).hom)).unit_spec
  change (characterRealUnit χ t : ℝ) =
    (Scheme.ΓSpecIso R).hom ((t ≫ χ.hom.hom).left.appTop gmCoordinate) at h
  exact (gmPoint_appTop_eq_eval (characterRealUnit χ t) gmCoordinate).trans (by
    simpa [gmCoordinate, LaurentPolynomial.eval₂_T] using h)

/-- The structure morphism with target the real base in the slice category. -/
def realBaseStructureMap (X : Over (Spec R)) : X ⟶ S :=
  Over.homMk X.hom (by
    have hs : (S).hom = 𝟙 (Spec R) := by simp [specOver]
    rw [hs]
    exact Category.comp_id X.hom)

local instance corootReflectionCharts (Q : Grp (Over (Spec R))) [IsAffine Q.X.left]
    [Smooth (Q.X.left ↘ Spec R)] :
    ChartedSpace (Fin (realPointsDimension Q.X.left) → ℝ) (S ⟶ Q.X) :=
  realPointsChartedSpace Q.X.left

local instance corootReflectionLieGroup (Q : Grp (Over (Spec R))) [IsAffine Q.X.left]
    [Smooth (Q.X.left ↘ Spec R)] :
    LieGroup 𝓘(ℝ, Fin (realPointsDimension Q.X.left) → ℝ) ∞ (S ⟶ Q.X) :=
  realPoints_lieGroup Q.X.left

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable (A G : Grp (Over (Spec R))) [IsAffine A.X.left] [IsAffine G.X.left]
  [Smooth (A.X.left ↘ Spec R)] [Smooth (G.X.left ↘ Spec R)]

local notation "IA" => 𝓘(ℝ, Fin (realPointsDimension A.X.left) → ℝ)
local notation "IG" => 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ)
local notation "IU" => 𝓘(ℝ, ℝ)
local notation "𝔤" => GroupLieAlgebra IG (S ⟶ G.X)
local notation "D" => derivedSeries ℝ 𝔤 1

private theorem injective_gmRealPoint : Function.Injective gmRealPoint := by
  intro x y h
  apply Units.ext
  have he (t : ℝˣ) : (Scheme.ΓSpecIso R).hom ((gmRealPoint t).left.appTop gmCoordinate) =
      (t : ℝ) := (gmPoint_appTop_eq_eval t gmCoordinate).trans (by
        simp [gmCoordinate, LaurentPolynomial.eval₂_T])
  rw [← he x, ← he y, h]

omit [IsAffine A.X.left] [Smooth (A.X.left ↘ Spec R)] in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a product of algebraic characters multiplies their values
at the original real point.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem characterRealUnit_mul (A : Grp (Over (Spec R))) [IsCommMonObj (𝔾ₘ R).X]
    (χ ψ : A ⟶ 𝔾ₘ R) (t : S ⟶ A.X) :
    characterRealUnit (χ * ψ) t = characterRealUnit χ t * characterRealUnit ψ t := by
  apply injective_gmRealPoint
  rw [gmRealPoint_characterRealUnit, gmRealPoint, gmPoint_mul]
  change _ = gmRealPoint (characterRealUnit χ t) * gmRealPoint (characterRealUnit ψ t)
  rw [gmRealPoint_characterRealUnit, gmRealPoint_characterRealUnit]
  change t ≫ (χ.hom.hom * ψ.hom.hom) = (t ≫ χ.hom.hom) * (t ≫ ψ.hom.hom)
  rw [MonObj.comp_mul]

omit [IsAffine A.X.left] [Smooth (A.X.left ↘ Spec R)] in
set_option backward.isDefEq.respectTransparency false in
/-- The trivial algebraic character takes value one at every real point.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem characterRealUnit_trivial (A : Grp (Over (Spec R))) [IsCommMonObj (𝔾ₘ R).X]
    (t : S ⟶ A.X) :
    characterRealUnit (1 : A ⟶ 𝔾ₘ R) t = 1 := by
  apply injective_gmRealPoint
  rw [gmRealPoint_characterRealUnit, gmRealPoint, gmPoint_one]
  change t ≫ (1 : A.X ⟶ (𝔾ₘ R).X) = 1
  rw [MonObj.comp_one]

set_option backward.isDefEq.respectTransparency false in
/-- A character evaluates on the real points of a cocharacter by the
integral exponent of their algebraic composite.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem characterRealUnit_cocharacterRealMap_of_eq_zpow
    {A : Grp (Over (Spec R))} (χ : CharacterGroup R A) (c : CocharacterGroup R A)
    (n : ℤ) (hn : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ n) (t : ℝˣ) :
    characterRealUnit χ (cocharacterRealMap c t) = t ^ n := by
  apply injective_gmRealPoint
  rw [gmRealPoint_characterRealUnit, cocharacterRealMap_apply, Category.assoc, hn,
    GrpObj.comp_zpow]
  have hid : gmRealPoint t ≫ 𝟙 (multiplicativeGroup R) = gmRealPoint t :=
    Category.comp_id _
  rw [hid]
  exact (gmRealPointHom.map_zpow t n).symm

/-- The real-point homomorphism of an algebraic character with values in the
usual multiplicative group of nonzero real numbers. -/
def characterRealUnitHom (χ : CharacterGroup R A) : (S ⟶ A.X) →* ℝˣ where
  toFun := characterRealUnit χ
  map_one' := by
    apply injective_gmRealPoint
    change gmRealPoint (characterRealUnit χ 1) = gmRealPointHom 1
    rw [gmRealPoint_characterRealUnit, map_one]
    exact ((yonedaGrp.map χ).app (op S)).hom.map_one
  map_mul' x y := by
    apply injective_gmRealPoint
    change gmRealPoint (characterRealUnit χ (x * y)) =
      gmRealPointHom (characterRealUnit χ x * characterRealUnit χ y)
    rw [gmRealPoint_characterRealUnit, map_mul gmRealPointHom]
    change (x * y) ≫ χ.hom.hom =
      gmRealPoint (characterRealUnit χ x) * gmRealPoint (characterRealUnit χ y)
    rw [gmRealPoint_characterRealUnit, gmRealPoint_characterRealUnit]
    exact ((yonedaGrp.map χ).app (op S)).hom.map_mul x y

omit [IsAffine A.X.left] [Smooth (A.X.left ↘ Spec R)] in
/-- An algebraic character has value one at the identity real point. -/
theorem characterRealUnit_one (χ : CharacterGroup R A) :
    characterRealUnit χ (1 : S ⟶ A.X) = 1 :=
  (characterRealUnitHom A χ).map_one

set_option backward.isDefEq.respectTransparency false in
/-- An algebraic character of the original split real torus is determined by the
differential of its real-point homomorphism at the identity. -/
private theorem characterRealUnit_mfderiv_injective (hA : IsSplitTorus ℝ A) :
    Function.Injective (fun χ : CharacterGroup R A ↦
      LieGroups.homLieDifferential (I := IA) (J := IU) (characterRealUnitHom A χ)) := by
  let : T2Space (S ⟶ A.X) := realPoints_t2Space A.X.left
  let : IsAffine ((𝔾ₘ R).X.left) := by
    change IsAffine (Spec (.of (LaurentPolynomial ℝ)))
    infer_instance
  intro χ ψ h
  apply Grp.hom_ext χ ψ
  apply eq_of_comp_squareRealPoints A hA
  intro p
  obtain ⟨γ, hcont, hzero, hone, hadd⟩ := square_exists_oneParameter A hA p
  let f : ContinuousMonoidHom (Multiplicative ℝ) (S ⟶ A.X) :=
    { toFun := fun t ↦ γ t.toAdd
      map_one' := hzero
      map_mul' := fun s t ↦ hadd s.toAdd t.toAdd
      continuous_toFun := hcont }
  obtain ⟨v, hv⟩ := exists_eq_mulInvariantOneParameterSubgroup (I := IA) f
  have hγ : ContMDiff IU IA ∞ γ := by
    have he : γ = fun t : ℝ ↦ mulInvariantOneParameterSubgroup v (.ofAdd t) := by
      funext t
      exact DFunLike.congr_fun hv (Multiplicative.ofAdd t)
    rw [he]
    exact contMDiff_mulInvariantOneParameterSubgroup v
  let u := characterRealUnitHom A χ
  let w := characterRealUnitHom A ψ
  have hu : ContMDiff IA IU ∞ u := contMDiff_characterRealUnit A χ
  have hw : ContMDiff IA IU ∞ w := contMDiff_characterRealUnit A ψ
  have heq : (u ∘ γ) = (w ∘ γ) := by
    apply smooth_oneParameter_eq_of_mfderiv_eq (hu.comp hγ) (hw.comp hγ)
    · simp only [Function.comp_apply, hzero, map_one]
    · simp only [Function.comp_apply, hzero, map_one]
    · intro s t
      simp only [Function.comp_apply, hadd, map_mul]
    · intro s t
      simp only [Function.comp_apply, hadd, map_mul]
    · rw [mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (hu.mdifferentiableAt (by simp))
          (hγ.mdifferentiableAt (by simp)) hzero,
        mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (hw.mdifferentiableAt (by simp))
          (hγ.mdifferentiableAt (by simp)) hzero]
      exact DFunLike.congr_fun h _
  have hval := congrFun heq 1
  change characterRealUnit χ (γ 1) = characterRealUnit ψ (γ 1) at hval
  rw [hone] at hval
  rw [← gmRealPoint_characterRealUnit, ← gmRealPoint_characterRealUnit, hval]

set_option backward.isDefEq.respectTransparency false in
/-- Differentiation of the scalar values of algebraic characters of the
original split real torus is injective. -/
theorem characterRealValue_mvfderiv_injective (hA : IsSplitTorus ℝ A) :
    Function.Injective (fun χ : CharacterGroup R A ↦
      mvfderiv IA (fun t : S ⟶ A.X ↦ (characterRealUnit χ t : ℝ)) (1 : S ⟶ A.X)) := by
  intro χ ψ h
  let a₁ : S ⟶ A.X := 1
  let c (ξ : CharacterGroup R A) : (S ⟶ A.X) → ℝˣ := @characterRealUnit A ξ
  let dval := mvfderiv IU (Units.val : ℝˣ → ℝ) (1 : ℝˣ)
  have hv : ContMDiff IU IU ∞ (Units.val : ℝˣ → ℝ) := Units.contMDiff_val
  have hcomp (ξ : CharacterGroup R A) :
      mvfderiv IA (Units.val ∘ c ξ) a₁ = dval.comp (mfderiv IA IU (c ξ) a₁) := by
    have hone : c ξ a₁ = (1 : ℝˣ) := map_one (characterRealUnitHom A ξ)
    have hc := mvfderiv_comp_of_eq (f := c ξ) (g := Units.val) (x := a₁)
      (hv.mdifferentiableAt (by simp))
      ((contMDiff_characterRealUnit A ξ).mdifferentiableAt (x := a₁) (by simp)) hone
    let d (t : ℝˣ) : ℝ →L[ℝ] ℝ := mvfderiv IU (Units.val : ℝˣ → ℝ) t
    have hd := congrArg d hone
    exact hc.trans (congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L.comp (mfderiv IA IU (c ξ) a₁)) hd)
  have hdval : Function.Injective dval := by
    change Function.Injective (mvfderiv IU (Units.val : ℝˣ → ℝ) (1 : ℝˣ))
    rw [mvfderiv, ← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((1 : ℝˣ) : ℝ)).injective.comp
      (LieGroups.lieAlgebraModelEquiv (I := IU) (G := ℝˣ)).injective
  change mvfderiv IA (Units.val ∘ c χ) a₁ = mvfderiv IA (Units.val ∘ c ψ) a₁ at h
  rw [hcomp χ, hcomp ψ] at h
  apply characterRealUnit_mfderiv_injective A hA
  exact ContinuousLinearMap.ext (fun v ↦ hdval (DFunLike.congr_fun h v))

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the scalar-valued character agrees with the
differential of the unit-valued character in the usual real-unit chart. -/
theorem characterRealValue_mvfderiv_eq_mfderiv
    (χ : CharacterGroup R A) (v : GroupLieAlgebra IA (S ⟶ A.X)) :
    @Eq ℝ (mvfderiv IA (fun t : S ⟶ A.X ↦ (characterRealUnit χ t : ℝ))
      (1 : S ⟶ A.X) v) (mfderiv IA IU (characterRealUnit χ) (1 : S ⟶ A.X) v) := by
  have hv : mfderiv IU IU (Units.val : ℝˣ → ℝ) (1 : ℝˣ) =
      ContinuousLinearMap.id ℝ ℝ := by
    change mfderiv IU IU (extChartAt IU (1 : ℝˣ)) (1 : ℝˣ) = _
    exact mfderiv_extChartAt_self
  have hval : ContMDiff IU IU ∞ (Units.val : ℝˣ → ℝ) := Units.contMDiff_val
  have h := mfderiv_comp_apply_of_eq (1 : S ⟶ A.X)
    (hval.mdifferentiableAt (x := (1 : ℝˣ)) (by simp))
    ((contMDiff_characterRealUnit A χ).mdifferentiableAt (by simp))
    (characterRealUnit_one A χ) v
  rw [hv] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The differential on the infinitesimal generator of a cocharacter is
the exponent of the character–cocharacter composite. -/
theorem character_cocharacter_differential_eq_of_zpow
    (χ : CharacterGroup R A) (c : CocharacterGroup R A) (m : ℤ)
    (hm : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ m) :
    mfderiv IA IU (characterRealUnit χ) (1 : S ⟶ A.X)
      (mfderiv IU IA (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) = (m : ℝ) := by
  have hpow := characterRealUnit_cocharacterRealMap_of_eq_zpow χ c m hm
  have hc : ContMDiff IU IA ∞ (cocharacterRealMap c) := by
    let : TopologicalSpace (points ℝ A.X.left ℝ) := realPointsTopology A.X.left
    let : ChartedSpace (Fin (realPointsDimension A.X.left) → ℝ) (points ℝ A.X.left ℝ) :=
      realPointsChartedSpace A.X.left
    let : LieGroup IA ∞ (points ℝ A.X.left ℝ) := realPoints_lieGroup A.X.left
    exact contMDiff_cocharacterRealMap A.X.left c
  have hχ := contMDiff_characterRealUnit A χ
  have hcomp := mfderiv_comp_apply_of_eq (1 : ℝˣ)
    (hχ.mdifferentiableAt (x := (1 : S ⟶ A.X)) (by simp))
    (hc.mdifferentiableAt (by simp)) (map_one (cocharacterRealMap c)) (1 : ℝ)
  have he := congrArg (fun f : ℝˣ → ℝˣ ↦ (mfderiv IU IU f (1 : ℝˣ) (1 : ℝ) : ℝ)) (funext hpow)
  exact hcomp.symm.trans (he.trans (mfderiv_zpow_unit_one m))

set_option backward.isDefEq.respectTransparency false in
/-- The integral exponent of the original character–cocharacter composite
is its value on the cocharacter's infinitesimal generator. -/
theorem character_cocharacter_pair_eq_zpow_of_differential
    (χ : CharacterGroup R A) (c : CocharacterGroup R A) (m : ℤ)
    (h : mfderiv IA IU (characterRealUnit χ) (1 : S ⟶ A.X)
      (mfderiv IU IA (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) = (m : ℝ)) :
    c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ m := by
  obtain ⟨n, hn⟩ := exists_multiplicativeGroup_hom_eq_zpow (c ≫ χ)
  change c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ n at hn
  have hnm : n = m := Int.cast_injective (α := ℝ)
    ((character_cocharacter_differential_eq_of_zpow A χ c n hn).symm.trans h)
  exact hnm ▸ hn

end Algebraic

end Langlands.RealCoveringGroups
