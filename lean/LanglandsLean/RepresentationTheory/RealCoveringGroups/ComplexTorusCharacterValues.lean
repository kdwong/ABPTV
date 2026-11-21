import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexNormalizerRootLinearAction
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusRealPoints
import LanglandsLean.AlgebraicGroups.RootData.CartanDeterminantIndex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Prescribed character values on the original complex split torus -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ
local notation "SC" => specOver ℝ ℂ

local instance complexTorusCharacterOver (A : Grp (Over (Spec R))) : A.X.left.Over (Spec R) := ⟨A.X.hom⟩
local instance complexTorusCharacterGrpObj (A : Grp (Over (Spec R))) :
    GrpObj (A.X.left.asOver (Spec R)) := A.grp
local instance complexTorusCharacterSmooth (A : Grp (Over (Spec R))) [h : Smooth A.X.hom] :
    Smooth (A.X.left ↘ Spec R) := h
local instance complexTorusCharacterTopology (A : Grp (Over (Spec R))) : TopologicalSpace (SR ⟶ A.X) :=
  realPointsTopology A.X.left
local instance complexTorusCharacterCharts (A : Grp (Over (Spec R))) [IsAffine A.X.left] [Smooth A.X.hom] :
    ChartedSpace (Fin (realPointsDimension A.X.left) → ℝ) (SR ⟶ A.X) :=
  realPointsChartedSpace A.X.left

local notation "Chart" A:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X A))) → ℝ)
local notation "Tangent" A:arg => GroupLieAlgebra (Chart A) (SR ⟶ Grp.X A)

private def characterValue {F : Type} [CommRing F] [Algebra ℝ F]
    {A : Grp (Over (Spec R))} (p : specOver ℝ F ⟶ A.X)
    (χ : CharacterGroup R A) : F :=
  (Scheme.ΓSpecIso (.of F)).hom (p.left.appTop (characterCoordinate R χ))

private theorem characterValue_comp {F : Type} [CommRing F] [Algebra ℝ F]
    {A B : Grp (Over (Spec R))} (p : specOver ℝ F ⟶ A.X) (e : A ⟶ B)
    (χ : CharacterGroup R B) :
    characterValue p (e ≫ χ) = characterValue (p ≫ e.hom.hom) χ := by
  unfold characterValue characterCoordinate
  rw [show (e ≫ χ).hom.hom = e.hom.hom ≫ χ.hom.hom from Grp.comp_hom_hom _ _]
  simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rfl

private def diagonalPointCharacter {F : Type} [CommRing F] [Algebra ℝ F]
    {L : Type} [AddCommGroup L] (p : specOver ℝ F ⟶ diagGroupOver R L) :
    Multiplicative L →* Fˣ :=
  (Units.map (Scheme.ΓSpecIso (.of F)).hom.hom.toMonoidHom).comp
    (diagGroupPointsEquiv R L (specOver ℝ F) p)

set_option backward.isDefEq.respectTransparency false in
private theorem characterValue_diagonal {F : Type} [CommRing F] [Algebra ℝ F]
    {L : Type} [AddCommGroup L] (p : specOver ℝ F ⟶ diagGroupOver R L) (m : L) :
    characterValue p (diagonalMonomialCharacter R L m) =
      (diagonalPointCharacter p (Multiplicative.ofAdd m) : F) := by
  rw [characterValue, characterCoordinate_diagonalMonomialCharacter]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_diagonalPoint_of_character {L : Type} [AddCommGroup L]
    (u : Multiplicative L →* ℂˣ) :
    ∃ p : SC ⟶ diagGroupOver R L, diagonalPointCharacter p = u := by
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  let p := (diagGroupPointsEquiv R L SC).symm (Units.map e.inv.hom.toMonoidHom |>.comp u)
  refine ⟨p, MonoidHom.ext fun m ↦ ?_⟩
  apply Units.ext
  change e.hom (↑(diagGroupPointsEquiv R L SC p m) : Γ((SC).left, ⊤)) = (u m : ℂ)
  simp only [p, Equiv.apply_symm_apply]
  exact e.inv_hom_id_apply (u m : ℂ)

set_option backward.isDefEq.respectTransparency false in
private def diagonalCharacterTangentHom
    (A : Grp (Over (Spec R))) [IsAffine A.X.left] [Smooth A.X.hom]
    {L : Type} [AddCommGroup L]
    (e : letI : GrpObj (diagGroupOver R L) := diagGroupOver.instGrpObj R L
      A ≅ Grp.mk (diagGroupOver R L)) :
    L →+ Module.Dual ℝ (Tangent A) := by
  let : Smooth (A.X.left ↘ Spec R) := ‹Smooth A.X.hom›
  let ψ (m : L) : CharacterGroup R A := e.hom ≫ diagonalMonomialCharacter R L m
  let f (m : L) (p : SR ⟶ A.X) : ℝ := characterRealUnit (ψ m) p
  have hf (m : L) : ContMDiff (Chart A) 𝓘(ℝ, ℝ) ∞ (f m) :=
    Units.contMDiff_val.comp (contMDiff_characterRealUnit A (ψ m))
  have hval (m : L) (p : SR ⟶ A.X) :
      f m p = (diagonalPointCharacter (p ≫ e.hom.hom.hom) (Multiplicative.ofAdd m) : ℝ) := by
    change (characterRealUnit (ψ m) p : ℝ) = _
    rw [characterRealUnit_val]
    exact (characterValue_comp p e.hom _).trans (characterValue_diagonal _ _)
  let d (m : L) := characterTangentFunctional A (ψ m)
  have hdadd (m n : L) : d (m + n) = d m + d n := by
    have he : f (m + n) = f m * f n := by
      funext p
      rw [Pi.mul_apply, hval, hval, hval]
      change (diagonalPointCharacter (p ≫ e.hom.hom.hom)
        (Multiplicative.ofAdd m * Multiplicative.ofAdd n) : ℝ) = _
      rw [map_mul, Units.val_mul]
    have h₁ (x : L) : f x 1 = 1 := congrArg Units.val (characterRealUnit_one A (ψ x))
    apply LinearMap.ext
    intro w
    change mvfderiv (Chart A) (f (m + n)) 1 w =
      mvfderiv (Chart A) (f m) 1 w + mvfderiv (Chart A) (f n) 1 w
    rw [he, mvfderiv_mul ((hf m).mdifferentiableAt (by simp))
      ((hf n).mdifferentiableAt (by simp)), h₁, h₁]
    simp only [one_smul, add_apply, add_comm]
  exact { toFun := d, map_zero' := by simpa using (hdadd 0 0).symm, map_add' := hdadd }

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- If the given cocharacter tangent generators span the real tangent space,
the order of the common kernel on complex points is bounded by the absolute
determinant of the pairing matrix, provided this determinant is one or two.

Blueprint: unitary_shimura.complex_torus_character_kernel
-/
theorem finite_and_card_complexPoints_trivial_on_characters
    (A : Grp (Over (Spec R))) [IsAffine A.X.left] [Smooth A.X.hom]
    (hA : IsSplitTorus ℝ A) {I : Type} [Fintype I] [DecidableEq I]
    (χ : I → CharacterGroup R A) (c : I → CocharacterGroup R A)
    (v : I → Tangent A)
    (hv : ∀ j, v j = mfderiv 𝓘(ℝ, ℝ) (Chart A) (cocharacterRealMap (c j))
      (1 : ℝˣ) (1 : ℝ))
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (M : Matrix I I ℤ) (hM : ∀ i j, characterTangentFunctional A (χ j) (v i) = (M i j : ℝ))
    (hd : M.det ≠ 0) (hcard : M.det.natAbs ≤ 2) :
    Finite {t : SC ⟶ A.X | ∀ i, pointAlgHom A.X.left t (characterCoordinate R (χ i)) = 1} ∧
      Nat.card {t : SC ⟶ A.X | ∀ i, pointAlgHom A.X.left t
        (characterCoordinate R (χ i)) = 1} ≤ M.det.natAbs := by
  classical
  let : Smooth (A.X.left ↘ Spec R) := ‹Smooth A.X.hom›
  obtain ⟨L, hfree, ⟨e⟩⟩ := (show IsSplitTorus ℝ A from hA)
  have hmodule : L.obj.isModule = AddCommGroup.toIntModule (↑L : Type) := Subsingleton.elim _ _
  let : Module ℤ (↑L : Type) := AddCommGroup.toIntModule _
  let ψ (m : L) : CharacterGroup R A := e.hom ≫ diagonalMonomialCharacter R L m
  let f (m : L) (p : SR ⟶ A.X) : ℝ := characterRealUnit (ψ m) p
  let d := diagonalCharacterTangentHom A (L := L) e
  have hZ (m : L) (i : I) : ∃ n : ℤ, d m (v i) = (n : ℝ) := by
    obtain ⟨n, hn⟩ := exists_multiplicativeGroup_hom_eq_zpow (c i ≫ ψ m)
    refine ⟨n, ?_⟩
    change mvfderiv (Chart A) (f m) 1 (v i) = _
    rw [hv, characterRealValue_mvfderiv_eq_mfderiv]
    exact character_cocharacter_differential_eq_of_zpow A (ψ m) (c i) n hn
  let P : L →+ (I → ℤ) :=
    { toFun := fun m i ↦ (hZ m i).choose
      map_zero' := by
        funext i
        apply Int.cast_injective (α := ℝ)
        rw [← (hZ 0 i).choose_spec, map_zero, LinearMap.zero_apply]
        simp
      map_add' := fun m n ↦ by
        funext i
        apply Int.cast_injective (α := ℝ)
        change (((hZ (m + n) i).choose : ℤ) : ℝ) =
          (((hZ m i).choose + (hZ n i).choose : ℤ) : ℝ)
        rw [Int.cast_add, ← (hZ (m + n) i).choose_spec, ← (hZ m i).choose_spec,
          ← (hZ n i).choose_spec, map_add, LinearMap.add_apply] }
  let p : L →ₗ[ℤ] (I → ℤ) := P.toIntLinearMap
  have hpval (m : L) (i : I) : (p m i : ℝ) = d m (v i) := (hZ m i).choose_spec.symm
  have hp : Function.Injective p := by
    intro m n h
    have hdn : d m = d n := by
      apply LinearMap.ext_on hspan
      rintro _ ⟨i, rfl⟩
      rw [← hpval m i, ← hpval n i, h]
    have hψ : ψ m = ψ n := by
      apply characterRealValue_mvfderiv_injective A hA
      apply ContinuousLinearMap.ext
      intro w
      exact DFunLike.congr_fun hdn w
    have he : diagonalMonomialCharacter R L m = diagonalMonomialCharacter R L n :=
      (cancel_epi e.hom).mp hψ
    have hm := congrArg (characterCoordinate R) he
    rw [characterCoordinate_diagonalMonomialCharacter,
      characterCoordinate_diagonalMonomialCharacter] at hm
    exact AddMonoidAlgebra.single_left_injective (by norm_num : (1 : ℝ) ≠ 0)
      ((Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.injective hm)
  have hmon (j : I) : ∃ m : L, ∀ {F : Type} [CommRing F] [Algebra ℝ F]
      (t : specOver ℝ F ⟶ A.X), characterValue t (χ j) = characterValue t (ψ m) := by
    obtain ⟨m, hm⟩ := @exists_characterCoordinate_eq_diagonalMonomial L L.obj.isAddCommGroup
      (hmodule ▸ hfree) (e.inv ≫ χ j)
    refine ⟨m, fun t ↦ ?_⟩
    rw [characterValue_comp]
    calc
      _ = characterValue t (e.hom ≫ e.inv ≫ χ j) := by
        rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
      _ = characterValue (t ≫ e.hom.hom.hom) (e.inv ≫ χ j) :=
        characterValue_comp t e.hom (e.inv ≫ χ j)
      _ = _ := by rw [characterValue, hm]; rfl
  let m (j : I) := (hmon j).choose
  have hdm (j : I) : d (m j) = characterTangentFunctional A (χ j) := by
    have hval' : f (m j) = fun x : SR ⟶ A.X ↦ (characterRealUnit (χ j) x : ℝ) := by
      funext x
      change (characterRealUnit (ψ (m j)) x : ℝ) = (characterRealUnit (χ j) x : ℝ)
      rw [characterRealUnit_val, characterRealUnit_val]
      exact ((hmon j).choose_spec x).symm
    change (mvfderiv (Chart A) (f (m j)) 1).toLinearMap = _
    rw [hval']
    rfl
  let b := Pi.basisFun ℤ I
  let a : (I → ℤ) →ₗ[ℤ] L := b.constr ℤ m
  have ha (j : I) : a (b j) = m j := b.constr_basis ℤ m j
  have hpa : p.comp a = M.toLin' := by
    apply b.ext
    intro j
    funext i
    apply Int.cast_injective (α := ℝ)
    change (p (a (b j)) i : ℝ) = (M.mulVec (b j) i : ℝ)
    rw [ha, hpval, hdm, hM, Pi.basisFun_apply, Matrix.mulVec_single_one]
    rfl
  obtain ⟨hqfinite, hqcard⟩ :=
    Langlands.RootData.finite_quotient_range_and_card_le_of_comp_eq_toLin a p hp M hpa hd
  let K := LinearMap.range a
  let : Finite (L ⧸ K) := hqfinite
  let Z := {t : SC ⟶ A.X | ∀ i,
    pointAlgHom A.X.left t (characterCoordinate R (χ i)) = 1}
  let u (x : Z) := diagonalPointCharacter (x.val ≫ e.hom.hom.hom)
  have hu : Function.Injective u := by
    intro x y h
    apply Subtype.ext
    apply (cancel_mono e.hom.hom.hom).mp
    apply (diagGroupPointsEquiv R L SC).injective
    apply MonoidHom.ext
    intro k
    apply Units.ext
    exact (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective
      (congrArg Units.val (DFunLike.congr_fun h k))
  have huK (x : Z) (k : L) (hk : k ∈ K) : u x (Multiplicative.ofAdd k) = 1 := by
    obtain ⟨w, rfl⟩ := hk
    let U : L →+ Additive ℂˣ := AddMonoidHom.toMultiplicativeLeft.symm (u x)
    have hUa : U.comp a.toAddMonoidHom = 0 := by
      apply AddMonoidHom.toIntLinearMap_injective
      apply b.ext
      intro j
      change U (a (b j)) = 0
      rw [ha]
      change u x (Multiplicative.ofAdd (m j)) = 1
      apply Units.ext
      change (u x (Multiplicative.ofAdd (m j)) : ℂ) = 1
      rw [← characterValue_diagonal, ← characterValue_comp, ← (hmon j).choose_spec x.val]
      exact x.property j
    exact DFunLike.congr_fun hUa w
  obtain ⟨hfin, hbound⟩ := Langlands.RootData.finite_and_card_le_of_trivial_on_range
    K (hqcard.trans hcard) u hu huK
  exact ⟨hfin, hbound.trans hqcard⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A real-linear functional on the differentials of characters can be
exponentiated to a complex point of the original split torus. -/
theorem exists_complexTorusPoint_of_characterFunctional
    (A : Grp (Over (Spec R))) [IsAffine A.X.left] [Smooth A.X.hom]
    (hA : IsSplitTorus ℝ A) (ell : Module.Dual ℝ (Tangent A) →ₗ[ℝ] ℝ) :
    ∃ t : SC ⟶ A.X, ∀ χ : CharacterGroup R A,
      pointAlgHom A.X.left t (characterCoordinate R χ) =
        Complex.exp ((ell (characterTangentFunctional A χ) : ℂ) * Complex.I) := by
  obtain ⟨L, hfree, ⟨e⟩⟩ := hA
  have hmodule : L.obj.isModule = AddCommGroup.toIntModule (↑L : Type) := Subsingleton.elim _ _
  let : Smooth (A.X.left ↘ Spec R) := ‹Smooth A.X.hom›
  let ψ (m : L) : CharacterGroup R A := e.hom ≫ diagonalMonomialCharacter R L m
  let f (m : L) (p : SR ⟶ A.X) : ℝ := characterRealUnit (ψ m) p
  let d := diagonalCharacterTangentHom A (L := L) e
  let z (m : L) : ℂ := (ell (d m) : ℂ) * Complex.I
  let u : Multiplicative L →* ℂˣ :=
    { toFun := fun m ↦ Units.mk0 (Complex.exp (z m.toAdd)) (Complex.exp_ne_zero _)
      map_one' := by apply Units.ext; simp [z]
      map_mul' := fun m n ↦ by
        apply Units.ext
        change Complex.exp (z (m.toAdd + n.toAdd)) =
          Complex.exp (z m.toAdd) * Complex.exp (z n.toAdd)
        simp only [z, map_add, Complex.ofReal_add, add_mul, Complex.exp_add] }
  obtain ⟨p, hp⟩ := exists_diagonalPoint_of_character u
  let t : SC ⟶ A.X := p ≫ e.inv.hom.hom
  refine ⟨t, fun χ ↦ ?_⟩
  obtain ⟨m, hm⟩ := @exists_characterCoordinate_eq_diagonalMonomial L L.obj.isAddCommGroup
    (hmodule ▸ hfree) (e.inv ≫ χ)
  have hχ {F : Type} [CommRing F] [Algebra ℝ F] (x : specOver ℝ F ⟶ A.X) :
      characterValue x χ = characterValue x (ψ m) := by
    rw [characterValue_comp]
    calc
      _ = characterValue x (e.hom ≫ e.inv ≫ χ) := by
        rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
      _ = characterValue (x ≫ e.hom.hom.hom) (e.inv ≫ χ) :=
        characterValue_comp x e.hom (e.inv ≫ χ)
      _ = _ := by rw [characterValue, hm]; rfl
  have hder : characterTangentFunctional A χ = d m := by
    have hx : (fun x : SR ⟶ A.X ↦ (characterRealUnit χ x : ℝ)) = f m := by
      funext x
      change (characterRealUnit χ x : ℝ) = (characterRealUnit (ψ m) x : ℝ)
      rw [characterRealUnit_val, characterRealUnit_val]
      exact hχ x
    change (mvfderiv (Chart A) _ 1).toLinearMap = (mvfderiv (Chart A) (f m) 1).toLinearMap
    rw [hx]
  have ht : t ≫ e.hom.hom.hom = p := by
    change (p ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = p
    rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  change characterValue t χ = _
  rw [hχ, characterValue_comp, ht, characterValue_diagonal, hp, hder]
  rfl

/-- Independently prescribed signs on characters with independent real
differentials are attained by a point of the original complex torus. Every
character whose differential is an integral combination of the prescribed
differentials takes a value of square one at this point. -/
theorem exists_complexTorusPoint_with_character_signs
    (A : Grp (Over (Spec R))) [IsAffine A.X.left] [Smooth A.X.hom]
    (hA : IsSplitTorus ℝ A) {J : Type*} (χ : J → CharacterGroup R A)
    (hi : LinearIndependent ℝ (fun j ↦ characterTangentFunctional A (χ j)))
    (neg : J → Bool) :
    ∃ t : SC ⟶ A.X,
      (∀ j, pointAlgHom A.X.left t (characterCoordinate R (χ j)) =
        if neg j then -1 else 1) ∧
      ∀ ψ : CharacterGroup R A,
        characterTangentFunctional A ψ ∈
          Submodule.span ℤ (Set.range (fun j ↦ characterTangentFunctional A (χ j))) →
        (pointAlgHom A.X.left t (characterCoordinate R ψ)) ^ 2 = 1 := by
  let v (j : J) := characterTangentFunctional A (χ j)
  let b := Module.Basis.span hi
  let c (j : J) : ℝ := if neg j then Real.pi else 0
  obtain ⟨ell, hell⟩ := (b.constr ℝ c).exists_extend
  have he (j : J) : ell (v j) = c j := by
    have h := DFunLike.congr_fun hell (b j)
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, b, Module.Basis.coe_span_apply,
      Module.Basis.constr_basis] using h
  obtain ⟨t, ht⟩ := exists_complexTorusPoint_of_characterFunctional A hA ell
  refine ⟨t, ?_, ?_⟩
  · intro j
    rw [ht, show ell (characterTangentFunctional A (χ j)) = c j from he j]
    cases h : neg j <;> simp [c, h, Complex.exp_pi_mul_I]
  · intro ψ hψ
    let P := Submodule.span ℤ ({Real.pi} : Set ℝ)
    have hsub : Submodule.span ℤ (Set.range v) ≤ P.comap (ell.restrictScalars ℤ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change ell (v j) ∈ P
      rw [he]
      change (if neg j then Real.pi else 0) ∈ P
      split
      · exact Submodule.subset_span (Set.mem_singleton _)
      · exact P.zero_mem
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n • Real.pi = ell (characterTangentFunctional A ψ) :=
      Submodule.mem_span_singleton.mp (hsub hψ)
    rw [ht, ← hn, pow_two, ← Complex.exp_add, zsmul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    calc
      _ = Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) := by
        congr 1
        ring
      _ = 1 := Complex.exp_int_mul_two_pi_mul_I n

/-- A prescription of signs on the simple roots of a split torus is attained
by an actual complex point at which every root takes a value of square one. -/
theorem exists_complexTorusPoint_with_simpleRoot_signs
    (A : Grp (Over (Spec R))) [IsAffine A.X.left] [Smooth A.X.hom]
    (hA : IsSplitTorus ℝ A) {J W : Type*} [AddCommGroup W] [Module ℝ W]
    (P : RootPairing J ℝ (Module.Dual ℝ W) W) (b : P.Base)
    (e : Tangent A ≃ₗ[ℝ] W) (χ : J → CharacterGroup R A)
    (hχ : ∀ j v, characterTangentFunctional A (χ j) v = P.root j (e v))
    (neg : b.support → Bool) :
    ∃ t : SC ⟶ A.X,
      (∀ j : b.support, pointAlgHom A.X.left t (characterCoordinate R (χ j)) =
        if neg j then -1 else 1) ∧
      ∀ j : J, (pointAlgHom A.X.left t (characterCoordinate R (χ j))) ^ 2 = 1 := by
  have hd (j : J) : characterTangentFunctional A (χ j) = e.dualMap (P.root j) :=
    LinearMap.ext (hχ j)
  have hb : LinearIndependent ℝ (fun j : b.support ↦ P.root j) := b.linearIndepOn_root
  have hi : LinearIndependent ℝ
      (fun j : b.support ↦ characterTangentFunctional A (χ j)) := by
    simp only [hd]
    exact hb.map' e.dualMap.toLinearMap (LinearMap.ker_eq_bot.mpr e.dualMap.injective)
  obtain ⟨t, ht, hsquare⟩ :=
    exists_complexTorusPoint_with_character_signs A hA (fun j : b.support ↦ χ j) hi neg
  refine ⟨t, ht, fun j ↦ hsquare (χ j) ?_⟩
  let U := Submodule.span ℤ
    (Set.range (fun i : b.support ↦ characterTangentFunctional A (χ i)))
  have hle : Submodule.span ℤ (P.root '' (b.support : Set J)) ≤
      U.comap (e.dualMap.toLinearMap.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change e.dualMap (P.root i) ∈ U
    rw [← hd]
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  rw [hd]
  exact hle (b.root_mem_span_int j)

end Langlands.RealCoveringGroups
