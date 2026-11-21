import LanglandsLean.AlgebraicGeometry.RealPoints
import LanglandsLean.AlgebraicGroups.Tori.CharacterGroup
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusScheme
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Compact subgroups of the real points of a split torus

In the regular-function topology every compact subgroup of the original real
points of a split torus is finite and has exponent dividing two. The existing
point equivalence for the group algebra identifies the evaluations used in the
proof with lattice characters. The point group retains its original group law.

## Knowledge base

The home node is `tori.split_torus_scheme`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Tori

local notation "RR" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

local instance diagonalRealPointGroup (L : Type) [AddCommGroup L] :
    Group (S ⟶ diagGroupOver RR L) :=
  ((yonedaGrp.obj (Grp.mk (diagGroupOver RR L))).obj (op S)).str

local instance diagonalOver (L : Type) [AddCommGroup L] :
    (diagGroupOver RR L).left.Over (Spec RR) := ⟨(diagGroupOver RR L).hom⟩

local instance diagonalGrpObj (L : Type) [AddCommGroup L] :
    GrpObj ((diagGroupOver RR L).left.asOver (Spec RR)) := diagGroupOver.instGrpObj RR L

local instance diagonalTopology (L : Type) [AddCommGroup L] :
    TopologicalSpace (S ⟶ diagGroupOver RR L) := realPointsTopology (diagGroupOver RR L).left

section Diagonalizable

variable (L : Type) [AddCommGroup L]

local notation "D" => diagGroupOver RR L
local notation "Coord" => AddMonoidAlgebra ℝ L

local instance : Algebra ℝ Γ((S).left, ⊤) := gammaAlgebra RR S

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_coordinate_mul (p q : S ⟶ D) :
    homOverToAlgHom RR Coord S (p * q) =
      HopfConvolution.convAlg (homOverToAlgHom RR Coord S p) (homOverToAlgHom RR Coord S q) := by
  let e := yonedaGrpObjIsoOfRepresentableBy
    (specObjOver RR Coord) (pointsPresheaf RR Coord) (specRepresentability RR Coord)
  exact (e.hom.app (op S)).hom.map_mul p q

private def diagonalValue (m : L) (p : S ⟶ D) : ℝ :=
  (Scheme.ΓSpecIso RR).hom (homOverToAlgHom RR Coord S p (AddMonoidAlgebra.single m 1))

private theorem diagonalValue_eq (m : L) (p : S ⟶ D) :
    diagonalValue L m p =
      (Scheme.ΓSpecIso RR).hom
        (↑(diagGroupPointsEquiv RR L S p (Multiplicative.ofAdd m)) : Γ((S).left, ⊤)) := rfl

private theorem diagonalValue_mul (m : L) (p q : S ⟶ D) :
    diagonalValue L m (p * q) = diagonalValue L m p * diagonalValue L m q := by
  have hc := (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℝ) (A := ℝ) m).comul_eq_tmul_self
  simp only [diagonalValue, diagonal_coordinate_mul, HopfConvolution.convAlg, AlgHom.comp_apply,
    Bialgebra.comulAlgHom_apply, hc, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]
  exact (Scheme.ΓSpecIso RR).hom.hom.map_mul _ _

private def diagonalValueHom (m : L) : (S ⟶ D) →* ℝ where
  toFun := diagonalValue L m
  map_mul' := diagonalValue_mul L m
  map_one' := by
    have h := diagonalValue_mul L m 1 1
    rw [mul_one] at h
    have hn : diagonalValue L m 1 ≠ 0 := by
      rw [diagonalValue_eq]
      exact Units.ne_zero (Units.map (Scheme.ΓSpecIso RR).hom.hom.toMonoidHom
        (diagGroupPointsEquiv RR L S 1 (Multiplicative.ofAdd m)))
    exact mul_left_cancel₀ hn (by rw [mul_one, ← h])

private theorem continuous_diagonalValue (m : L) : Continuous (diagonalValue L m) :=
  continuous_realPointsEvaluation (D).left
    ((Scheme.ΓSpecIso (.of Coord)).inv (AddMonoidAlgebra.single m 1))

private theorem diagonalPoint_ext {p q : S ⟶ D}
    (h : ∀ m : L, diagonalValue L m p = diagonalValue L m q) : p = q := by
  apply (diagGroupPointsEquiv RR L S).injective
  ext m
  apply (Scheme.ΓSpecIso RR).commRingCatIsoToRingEquiv.injective
  exact (diagonalValue_eq L m p).symm.trans ((h m).trans (diagonalValue_eq L m q))

set_option backward.isDefEq.respectTransparency false in
private def diagonalEvaluation (p : S ⟶ D) : Coord →ₐ[ℝ] ℝ where
  toRingHom := (Scheme.ΓSpecIso RR).hom.hom.comp (homOverToAlgHom RR Coord S p).toRingHom
  commutes' r := by
    change (Scheme.ΓSpecIso RR).hom (homOverToAlgHom RR Coord S p (algebraMap ℝ Coord r)) = r
    rw [AlgHom.commutes]
    change ((Scheme.ΓSpecIso RR).inv ≫ (S).hom.appTop ≫ (Scheme.ΓSpecIso RR).hom) r = r
    have hS : (S).hom = 𝟙 (Spec RR) := by simp [specOver]
    simp only [hS, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_diagonal_scale :
    ∃ q : ℝ × (S ⟶ D) → (S ⟶ D), Continuous q ∧
      ∀ t p m, diagonalValue L m (q (t, p)) = Real.exp (t * Real.log (diagonalValue L m p)) := by
  let u (p : S ⟶ D) : Multiplicative L →* ℝˣ :=
    (Units.map (Scheme.ΓSpecIso RR).hom.hom.toMonoidHom).comp (diagGroupPointsEquiv RR L S p)
  let c (t : ℝ) (p : S ⟶ D) : Multiplicative L →* ℝˣ :=
    { toFun := fun m ↦ Units.mk0 (Real.exp (t * Real.log (u p m : ℝ))) (Real.exp_ne_zero _)
      map_one' := by apply Units.ext; simp
      map_mul' := fun m n ↦ by
        apply Units.ext
        simp only [Units.val_mk0, map_mul, Units.val_mul, Real.log_mul (u p m).ne_zero (u p n).ne_zero]
        rw [mul_add, Real.exp_add] }
  let q (z : ℝ × (S ⟶ D)) : S ⟶ D := (diagGroupPointsEquiv RR L S).symm
    ((Units.map (Scheme.ΓSpecIso RR).inv.hom.toMonoidHom).comp (c z.1 z.2))
  have hq (t : ℝ) (p : S ⟶ D) (m : L) :
      diagonalValue L m (q (t, p)) = Real.exp (t * Real.log (diagonalValue L m p)) := by
    rw [diagonalValue_eq, Equiv.apply_symm_apply]
    change (Scheme.ΓSpecIso RR).hom ((Scheme.ΓSpecIso RR).inv
      (Real.exp (t * Real.log (u p (.ofAdd m) : ℝ)))) = _
    exact Iso.inv_hom_id_apply _ _
  refine ⟨q, ?_, hq⟩
  apply (continuous_realPoints_iff (D).left q).mpr
  intro f
  let e := (Scheme.ΓSpecIso (.of Coord)).commRingCatIsoToRingEquiv
  have he (z : ℝ × (S ⟶ D)) : diagonalEvaluation L (q z) (e f) =
      realPointsEvaluation (D).left (q z) f := by
    change (Scheme.ΓSpecIso RR).hom ((q z).left.appTop
      ((Scheme.ΓSpecIso (.of Coord)).inv ((Scheme.ΓSpecIso (.of Coord)).hom f))) = _
    exact congrArg (fun a : Γ((D).left, ⊤) ↦ (Scheme.ΓSpecIso RR).hom ((q z).left.appTop a))
      (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of Coord)) f)
  simp only [← he]
  apply AddMonoidAlgebra.induction_on (motive := fun a : Coord ↦
    Continuous (fun z ↦ diagonalEvaluation L (q z) a)) (e f)
  · intro m
    change Continuous (fun z ↦ diagonalValue L m (q z))
    simp only [show ∀ z : ℝ × (S ⟶ D), diagonalValue L m (q z) =
      Real.exp (z.1 * Real.log (diagonalValue L m z.2)) from fun z ↦ hq z.1 z.2 m]
    have hlog : Continuous (fun z : ℝ × (S ⟶ D) ↦ Real.log (diagonalValue L m z.2)) :=
      ((continuous_diagonalValue L m).comp continuous_snd).log (fun z ↦ (u z.2 (.ofAdd m)).ne_zero)
    exact Real.continuous_exp.comp (continuous_fst.mul hlog)
  · intro a b ha hb
    simp only [map_add]
    exact continuous_add.comp (ha.prodMk hb)
  · intro r a ha
    simp only [map_smul, smul_eq_mul]
    exact continuous_mul.comp (continuous_const.prodMk ha)

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_square_exists_oneParameter (p : S ⟶ D) :
    ∃ γ : ℝ → (S ⟶ D), Continuous γ ∧ γ 0 = 1 ∧ γ 1 = p ^ 2 ∧
      ∀ s t, γ (s + t) = γ s * γ t := by
  obtain ⟨q, hcont, hq⟩ := exists_diagonal_scale L
  let γ (t : ℝ) := q (t * 2, p)
  refine ⟨γ, hcont.comp ((continuous_id.mul continuous_const).prodMk continuous_const), ?_, ?_, ?_⟩
  · apply diagonalPoint_ext L
    intro m
    change diagonalValue L m (q (0 * 2, p)) = diagonalValueHom L m 1
    rw [hq, zero_mul, zero_mul, Real.exp_zero, map_one]
  · apply diagonalPoint_ext L
    intro m
    change diagonalValue L m (q (1 * 2, p)) = diagonalValueHom L m (p ^ 2)
    rw [hq, one_mul, map_pow]
    have hn : diagonalValue L m p ≠ 0 :=
      (Units.map (Scheme.ΓSpecIso RR).hom.hom.toMonoidHom
        (diagGroupPointsEquiv RR L S p (Multiplicative.ofAdd m))).ne_zero
    change Real.exp (2 * Real.log (diagonalValue L m p)) = (diagonalValue L m p) ^ 2
    rw [← Real.log_abs, two_mul, Real.exp_add, Real.exp_log (abs_pos.mpr hn), ← pow_two, sq_abs]
  · intro s t
    apply diagonalPoint_ext L
    intro m
    simp only [γ, diagonalValue_mul, hq, add_mul, Real.exp_add]

set_option backward.isDefEq.respectTransparency false in
private theorem diagonalValue_sq_injective [Module.Free ℤ L] :
    Function.Injective (fun m : L ↦ (powMonoidHom 2).comp (diagonalValueHom L m)) := by
  intro m n h
  let b := Module.Free.chooseBasis ℤ L
  apply (b.ext_elem_iff).mpr
  intro i
  let u : ℝˣ := Units.mk0 2 (by norm_num)
  let c : Multiplicative L →* ℝˣ :=
    { toFun := fun x ↦ u ^ b.repr x.toAdd i
      map_one' := by change u ^ b.repr 0 i = 1; simp
      map_mul' := fun x y ↦ by
        change u ^ b.repr (x.toAdd + y.toAdd) i =
          u ^ b.repr x.toAdd i * u ^ b.repr y.toAdd i
        rw [map_add, Finsupp.add_apply, zpow_add] }
  let p : S ⟶ D := (diagGroupPointsEquiv RR L S).symm
    ((Units.map (Scheme.ΓSpecIso RR).inv.hom.toMonoidHom).comp c)
  have hpchar : diagGroupPointsEquiv RR L S p =
      (Units.map (Scheme.ΓSpecIso RR).inv.hom.toMonoidHom).comp c :=
    (diagGroupPointsEquiv RR L S).apply_symm_apply _
  have hv (x : L) : diagonalValue L x p = (2 : ℝ) ^ b.repr x i := by
    rw [diagonalValue_eq, hpchar]
    change (Scheme.ΓSpecIso RR).hom ((Scheme.ΓSpecIso RR).inv (↑(u ^ b.repr x i) : ℝ)) = _
    rw [Iso.inv_hom_id_apply, Units.val_zpow_eq_zpow_val]
    rfl
  have hp := congrArg (fun f : (S ⟶ D) →* ℝ ↦ f p) h
  change diagonalValue L m p ^ 2 = diagonalValue L n p ^ 2 at hp
  rw [hv, hv, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at hp
  have he := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) hp
  omega

private theorem diagonalEvaluation_eq_sum (p : S ⟶ D) (a : Coord) :
    diagonalEvaluation L p a =
      ∑ m ∈ a.coeff.support, a.coeff m * diagonalValue L m p := by
  conv_lhs => rw [← (AddMonoidAlgebra.lift ℝ ℝ L).apply_symm_apply (diagonalEvaluation L p),
    AddMonoidAlgebra.lift_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_exists_weight_sum [Module.Free ℤ L]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (r : (S ⟶ D) →* Module.End ℝ V) (x : V)
    (hreg : ∀ ℓ : V →ₗ[ℝ] ℝ, ∃ a : Coord, ∀ p : S ⟶ D,
      diagonalEvaluation L p a = ℓ (r p x)) :
    ∃ (s : Finset L) (w : s → V), x = ∑ m, w m ∧
      ∀ m p, r p (w m) = diagonalValue L m p • w m := by
  classical
  let b := Module.finBasis ℝ V
  choose a ha using fun i ↦ hreg (b.coord i)
  let s : Finset L := Finset.univ.biUnion fun i ↦ (a i).coeff.support
  let w (m : s) := b.equivFun.symm (fun i ↦ (a i).coeff m)
  let χ (m : s) := diagonalValueHom L m
  have hw (m : s) (i : Fin (Module.finrank ℝ V)) : b.coord i (w m) = (a i).coeff m := by
    change b.repr (w m) i = _
    rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hsum (p : S ⟶ D) : r p x = ∑ m : s, χ m p • w m := by
    apply b.equivFun.injective
    funext i
    simp only [b.equivFun_apply, ← b.coord_apply]
    rw [← ha i p, diagonalEvaluation_eq_sum]
    simp only [map_sum, map_smul, hw, smul_eq_mul]
    change (∑ m ∈ (a i).coeff.support, (a i).coeff m * diagonalValue L m p) =
      ∑ m : s, diagonalValue L m p * (a i).coeff m
    calc
      (∑ m ∈ (a i).coeff.support, (a i).coeff m * diagonalValue L m p) =
          ∑ m ∈ (a i).coeff.support, diagonalValue L m p * (a i).coeff m :=
        Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      _ = ∑ m ∈ s, diagonalValue L m p * (a i).coeff m :=
        Finset.sum_subset (f := fun m ↦ diagonalValue L m p * (a i).coeff m)
          (Finset.subset_biUnion_of_mem (fun j ↦ (a j).coeff.support) (Finset.mem_univ i))
          (fun m _ hm ↦ by rw [Finsupp.notMem_support_iff.mp hm, mul_zero])
      _ = _ := (Finset.sum_coe_sort s (fun m ↦ diagonalValue L m p * (a i).coeff m)).symm
  have hinj : Function.Injective (diagonalValueHom L) := by
    intro m n h
    exact diagonalValue_sq_injective L (congrArg ((powMonoidHom 2).comp) h)
  have hli : LinearIndependent ℝ (fun m : s ↦ (χ m : (S ⟶ D) → ℝ)) :=
    (linearIndependent_monoidHom (S ⟶ D) ℝ).comp χ (hinj.comp Subtype.val_injective)
  have hrel (p q : S ⟶ D) : ∑ m : s, χ m q • (r p (w m) - χ m p • w m) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    calc
      (∑ m : s, χ m q • r p (w m)) = r p (r q x) := by
        rw [hsum q, map_sum]
        simp only [map_smul]
      _ = r (p * q) x := by rw [map_mul]; rfl
      _ = _ := by
        rw [hsum (p * q)]
        simp only [map_mul, smul_smul, mul_comm]
  refine ⟨s, w, ?_, fun m p ↦ sub_eq_zero.mp ?_⟩
  · simpa only [map_one, Module.End.one_apply, one_smul] using hsum 1
  · apply b.equivFun.injective
    funext i
    let k (j : s) := b.coord i (r p (w j) - χ j p • w j)
    have hk : ∑ j : s, k j • (χ j : (S ⟶ D) → ℝ) = 0 := by
      funext q
      have he := congrArg (b.coord i) (hrel p q)
      simpa only [map_sum, map_zero, map_smul, Pi.smul_apply, Finset.sum_apply, Pi.zero_apply,
        smul_eq_mul, mul_comm, k] using he
    have hz := (Fintype.linearIndependent_iff.mp hli) k hk m
    simp only [b.equivFun_apply, ← b.coord_apply, map_zero, Finsupp.zero_apply]
    exact hz

private theorem diagonalEvaluation_eq_zero_of_squares [Module.Free ℤ L] (a : Coord)
    (ha : ∀ p : S ⟶ D, diagonalEvaluation L (p ^ 2) a = 0) : a = 0 := by
  let χ := fun m : L ↦ (powMonoidHom 2).comp (diagonalValueHom L m)
  have hli : LinearIndependent ℝ (fun m : L ↦ (χ m : (S ⟶ D) → ℝ)) :=
    (linearIndependent_monoidHom (S ⟶ D) ℝ).comp χ (diagonalValue_sq_injective L)
  have h : a.coeff = 0 := (linearIndependent_iff.mp hli) a.coeff (by
    funext p
    have hp := ha p
    conv at hp => lhs; rw [← (AddMonoidAlgebra.lift ℝ ℝ L).apply_symm_apply
      (diagonalEvaluation L (p ^ 2)), AddMonoidAlgebra.lift_apply]
    change a.coeff.sum (fun m r ↦ r • diagonalValueHom L m (p ^ 2)) = 0 at hp
    simp only [map_pow, Finsupp.sum] at hp
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply]
    exact hp)
  exact AddMonoidAlgebra.coeff_injective (h.trans rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_ext_of_squares [Module.Free ℤ L] {X : Over (Spec RR)}
    [IsAffine X.left] (f g : D ⟶ X) (h : ∀ p : S ⟶ D, (p ^ 2) ≫ f = (p ^ 2) ≫ g) :
    f = g := by
  apply Over.OverMorphism.ext
  apply AlgebraicGeometry.ext_of_isAffine
  ext a
  let e := (Scheme.ΓSpecIso (.of Coord)).commRingCatIsoToRingEquiv
  apply e.injective
  apply sub_eq_zero.mp
  apply diagonalEvaluation_eq_zero_of_squares L
  intro p
  have he (b : Γ((D).left, ⊤)) :
      diagonalEvaluation L (p ^ 2) (e b) =
        (Scheme.ΓSpecIso RR).hom ((p ^ 2).left.appTop b) := by
    change (Scheme.ΓSpecIso RR).hom
      ((p ^ 2).left.appTop ((Scheme.ΓSpecIso (.of Coord)).inv
        ((Scheme.ΓSpecIso (.of Coord)).hom b))) = _
    rw [Iso.hom_inv_id_apply]
  rw [map_sub, he, he]
  apply sub_eq_zero.mpr
  have hp := congrArg (fun u : S ⟶ X ↦ (Scheme.ΓSpecIso RR).hom (u.left.appTop a)) (h p)
  simpa only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using hp

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_exists_monomial_of_regular_character [Module.Free ℤ L]
    (v : (S ⟶ D) →* ℝ) (a : Coord)
    (ha : ∀ p, diagonalEvaluation L p a = v p) :
    ∃ m : L, ∀ p, v p = diagonalValue L m p := by
  let r : (S ⟶ D) →* Module.End ℝ ℝ := (algebraMap ℝ (Module.End ℝ ℝ)).toMonoidHom.comp v
  have hr (p : S ⟶ D) (x : ℝ) : r p x = v p * x := by
    change (algebraMap ℝ (Module.End ℝ ℝ) (v p)) x = _
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hreg (ℓ : ℝ →ₗ[ℝ] ℝ) : ∃ b : Coord, ∀ p : S ⟶ D,
      diagonalEvaluation L p b = ℓ (r p 1) := by
    refine ⟨ℓ 1 • a, fun p ↦ ?_⟩
    rw [map_smul, ha, hr, mul_one]
    calc
      ℓ 1 • v p = v p • ℓ 1 := mul_comm _ _
      _ = ℓ (v p • 1) := (ℓ.map_smul _ _).symm
      _ = ℓ (v p) := by rw [smul_eq_mul, mul_one]
  obtain ⟨s, w, hsum, hw⟩ := diagonal_exists_weight_sum L r (1 : ℝ) hreg
  obtain ⟨j, hj⟩ : ∃ j : s, w j ≠ 0 := by
    by_contra! hn
    simp [hn] at hsum
  have hv (p : S ⟶ D) : v p = diagonalValue L (j : L) p := by
    apply mul_right_cancel₀ hj
    have hh := hw j p
    change r p (w j) = diagonalValue L (j : L) p • w j at hh
    rw [hr, smul_eq_mul] at hh
    exact hh
  exact ⟨j, hv⟩

set_option backward.isDefEq.respectTransparency false in
/-- The regular coordinate of a character of a split diagonalizable group
is a single lattice monomial. -/
theorem exists_characterCoordinate_eq_diagonalMonomial [Module.Free ℤ L]
    (χ : CharacterGroup RR (Grp.mk D)) :
    ∃ m : L, characterCoordinate RR χ =
      characterCoordinate RR (diagonalMonomialCharacter RR L m) := by
  let D₁ := diagGroupOver RR ℤ
  let χR : (S ⟶ D) →* (S ⟶ D₁) := ((yonedaGrp.map χ).app (op S)).hom
  let v : (S ⟶ D) →* ℝ := (diagonalValueHom ℤ 1).comp χR
  let e := Scheme.ΓSpecIso (.of Coord)
  let a : Coord := e.hom (characterCoordinate RR χ)
  have ha (p : S ⟶ D) : diagonalEvaluation L p a = v p := by
    change (Scheme.ΓSpecIso RR).hom ((p.left.appTop
      (e.inv (e.hom (characterCoordinate RR χ))))) = diagonalValue ℤ 1 (p ≫ χ.hom.hom)
    rw [Iso.hom_inv_id_apply]
    change (Scheme.ΓSpecIso RR).hom (p.left.appTop (χ.hom.hom.left.appTop _)) =
      (Scheme.ΓSpecIso RR).hom ((p ≫ χ.hom.hom).left.appTop _)
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  obtain ⟨j, hv⟩ := diagonal_exists_monomial_of_regular_character L v a ha
  refine ⟨j, ?_⟩
  rw [characterCoordinate_diagonalMonomialCharacter]
  apply e.commRingCatIsoToRingEquiv.injective
  change a = e.hom (e.inv (AddMonoidAlgebra.single (j : L) 1))
  rw [Iso.inv_hom_id_apply, ← sub_eq_zero]
  apply diagonalEvaluation_eq_zero_of_squares L
  intro p
  rw [map_sub, ha, hv]
  exact sub_self _

set_option backward.isDefEq.respectTransparency false in
/-- Every endomorphism of the original real multiplicative group scheme is an
integer power of its identity morphism under the pointwise group law. -/
theorem exists_multiplicativeGroup_hom_eq_zpow (f : 𝔾ₘ RR ⟶ 𝔾ₘ RR) :
    ∃ m : ℤ, f.hom.hom = (𝟙 (multiplicativeGroup RR)) ^ m := by
  let D₁ := diagGroupOver RR ℤ
  let C := LaurentPolynomial ℝ
  let e := Scheme.ΓSpecIso (.of C)
  let fR : (S ⟶ D₁) →* (S ⟶ D₁) := ((yonedaGrp.map f).app (op S)).hom
  let v : (S ⟶ D₁) →* ℝ := (diagonalValueHom ℤ 1).comp fR
  let a : C := e.hom (f.hom.hom.left.appTop (e.inv (AddMonoidAlgebra.single 1 1)))
  have ha (p : S ⟶ D₁) : diagonalEvaluation ℤ p a = v p := by
    change (Scheme.ΓSpecIso RR).hom ((p.left.appTop (e.inv (e.hom
      (f.hom.hom.left.appTop (e.inv (AddMonoidAlgebra.single 1 1))))))) =
      diagonalValue ℤ 1 (p ≫ f.hom.hom)
    rw [Iso.hom_inv_id_apply]
    change (Scheme.ΓSpecIso RR).hom (p.left.appTop (f.hom.hom.left.appTop
      (e.inv (AddMonoidAlgebra.single 1 1)))) =
      (Scheme.ΓSpecIso RR).hom ((p ≫ f.hom.hom).left.appTop (e.inv (AddMonoidAlgebra.single 1 1)))
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rfl
  obtain ⟨j, hv⟩ := diagonal_exists_monomial_of_regular_character ℤ v a ha
  have hpow (m : ℤ) (p : S ⟶ D₁) :
      diagonalValue ℤ m p = diagonalValue ℤ 1 p ^ m := by
    let u := (Units.map (Scheme.ΓSpecIso RR).hom.hom.toMonoidHom).comp
      (diagGroupPointsEquiv RR ℤ S p)
    have hm : Multiplicative.ofAdd m = (Multiplicative.ofAdd (1 : ℤ)) ^ m := by
      change m = m • (1 : ℤ)
      simp
    change (u (Multiplicative.ofAdd m) : ℝ) = (u (Multiplicative.ofAdd 1) : ℝ) ^ m
    rw [hm, map_zpow, Units.val_zpow_eq_zpow_val]
  have hpoint (p : S ⟶ D₁) : fR p = p ^ (j : ℤ) := by
    apply diagonalPoint_ext ℤ
    intro m
    rw [hpow m (fR p), hpow m (p ^ (j : ℤ))]
    congr 1
    calc
      diagonalValue ℤ 1 (fR p) = diagonalValue ℤ (j : ℤ) p := hv p
      _ = diagonalValue ℤ 1 p ^ (j : ℤ) := hpow _ _
      _ = diagonalValue ℤ 1 (p ^ (j : ℤ)) := ((diagonalValueHom ℤ 1).map_zpow p _).symm
  refine ⟨j, ?_⟩
  change (f.hom.hom : D₁ ⟶ D₁) = (𝟙 D₁) ^ (j : ℤ)
  let : IsAffine D₁.left := inferInstanceAs (IsAffine (Spec (.of C)))
  apply diagonal_ext_of_squares ℤ (X := D₁)
  intro p
  rw [GrpObj.comp_zpow, Category.comp_id]
  exact hpoint (p ^ 2)

private theorem diagonalPoint_ext_basis {Idx : Type*} (b : Module.Basis Idx ℤ L) {p q : S ⟶ D}
    (h : ∀ i, diagonalValue L (b i) p = diagonalValue L (b i) q) : p = q := by
  apply (diagGroupPointsEquiv RR L S).injective
  apply MonoidHom.toAdditive.injective
  apply AddMonoidHom.toIntLinearMap_injective
  apply b.ext
  intro i
  apply congrArg Additive.ofMul
  apply Units.ext
  apply (Scheme.ΓSpecIso RR).commRingCatIsoToRingEquiv.injective
  exact (diagonalValue_eq L (b i) p).symm.trans ((h i).trans (diagonalValue_eq L (b i) q))

private theorem finite_diagonal_sq_eq_one [Module.Free ℤ L] [Module.Finite ℤ L] :
    Finite {p : S ⟶ D // p ^ 2 = 1} := by
  let b := Module.Free.chooseBasis ℤ L
  let Q := {x : ℝ // x = 1 ∨ x = -1}
  let : Finite Q := (((Set.finite_singleton (-1 : ℝ)).insert 1).to_subtype)
  let f (p : {p : S ⟶ D // p ^ 2 = 1}) (i : Module.Free.ChooseBasisIndex ℤ L) : Q :=
    ⟨diagonalValue L (b i) p.val, sq_eq_one_iff.mp (by
      change (diagonalValueHom L (b i) p.val) ^ 2 = 1
      rw [← map_pow, p.property, map_one])⟩
  apply Finite.of_injective f
  intro p q hpq
  apply Subtype.ext
  apply diagonalPoint_ext_basis L b
  intro i
  exact congrArg Subtype.val (congrFun hpq i)

set_option backward.isDefEq.respectTransparency false in
private def diagonalSubgroup_mulEquiv_signs {Idx : Type*} (b : Module.Basis Idx ℤ L)
    (H : Subgroup (S ⟶ D)) (hH : ∀ p : S ⟶ D, p ∈ H ↔ p ^ 2 = 1) :
    H ≃* (Idx → rootsOfUnity 2 ℝ) := by
  let ev (i : Idx) := diagonalValueHom L (b i)
  let f : H →* (Idx → rootsOfUnity 2 ℝ) :=
    { toFun := fun p i ↦ rootsOfUnity.mkOfPowEq (n := 2) (ev i p.val) (by
        rw [← map_pow, (hH _).mp p.property, map_one])
      map_one' := funext fun i ↦ rootsOfUnity.coe_injective (by
        change ev i 1 = 1
        exact map_one (ev i))
      map_mul' := fun p q ↦ funext fun i ↦ rootsOfUnity.coe_injective (by
        change ev i (p.val * q.val) = ev i p.val * ev i q.val
        exact map_mul (ev i) _ _) }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hpq
    apply Subtype.ext
    apply diagonalPoint_ext_basis L b
    intro i
    exact congrArg (fun z : rootsOfUnity 2 ℝ ↦ (z.val : ℝ)) (congrFun hpq i)
  · intro z
    let values (i : Idx) : Additive ℝˣ := Additive.ofMul (z i).val
    let c : Multiplicative L →* ℝˣ := MonoidHom.toAdditive.symm (b.constr ℤ values).toAddMonoidHom
    let χ := (Units.map (Scheme.ΓSpecIso RR).inv.hom.toMonoidHom).comp c
    let p := (diagGroupPointsEquiv RR L S).symm χ
    have hc (i : Idx) : c (Multiplicative.ofAdd (b i)) = (z i).val :=
      congrArg Additive.toMul (b.constr_basis ℤ values i)
    have heval (i : Idx) : diagonalValue L (b i) p = ((z i).val : ℝ) := by
      rw [diagonalValue_eq, Equiv.apply_symm_apply]
      change (Scheme.ΓSpecIso RR).hom
        ((Scheme.ΓSpecIso RR).inv (↑(c (Multiplicative.ofAdd (b i))) : ℝ)) = _
      rw [Iso.inv_hom_id_apply, hc]
    have hp : p ^ 2 = 1 := by
      apply diagonalPoint_ext_basis L b
      intro i
      change ev i (p ^ 2) = ev i 1
      rw [map_pow, map_one]
      change diagonalValue L (b i) p ^ 2 = 1
      rw [heval]
      exact (mem_rootsOfUnity' 2 _).mp (z i).property
    refine ⟨⟨p, (hH _).mpr hp⟩, funext fun i ↦ ?_⟩
    exact rootsOfUnity.coe_injective (heval i)

private theorem abs_le_one_of_compact {H : Type*} [Group H] [TopologicalSpace H]
    [CompactSpace H] (c : H →* ℝ) (hc : Continuous c) (x : H) : |c x| ≤ 1 := by
  obtain ⟨C, hC⟩ := (isCompact_range hc.abs).bddAbove
  by_contra! hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hx
  have hb : |c (x ^ n)| ≤ C := hC (Set.mem_range_self (x ^ n))
  rw [map_pow, abs_pow] at hb
  exact hn.not_ge hb

private theorem sq_eq_one_of_compact_character {H : Type*} [Group H] [TopologicalSpace H]
    [CompactSpace H] (c : H →* ℝ) (hc : Continuous c) (x : H) : c x ^ 2 = 1 := by
  have h₁ := abs_le_one_of_compact c hc x
  have h₂ := abs_le_one_of_compact c hc x⁻¹
  have hm : |c x| * |c x⁻¹| = 1 := by rw [← abs_mul, ← map_mul, mul_inv_cancel, map_one, abs_one]
  have he : |c x| = 1 := le_antisymm h₁ (calc
    1 = |c x| * |c x⁻¹| := hm.symm
    _ ≤ |c x| * 1 := mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
    _ = |c x| := mul_one _)
  rw [← sq_abs, he, one_pow]

private theorem diagSubgroup_finite_and_sq_eq_one [Module.Free ℤ L] [Module.Finite ℤ L]
    (H : Subgroup (S ⟶ D)) [CompactSpace H] : Finite H ∧ ∀ x : H, x ^ 2 = 1 := by
  have hs (x : H) : (x.val : S ⟶ D) ^ 2 = 1 := by
    apply diagonalPoint_ext L
    intro m
    change diagonalValueHom L m (x.val ^ 2) = diagonalValueHom L m 1
    rw [map_pow, map_one]
    exact sq_eq_one_of_compact_character ((diagonalValueHom L m).comp H.subtype)
      ((continuous_diagonalValue L m).comp continuous_subtype_val) x
  let : Finite {p : S ⟶ D // p ^ 2 = 1} := finite_diagonal_sq_eq_one L
  exact ⟨Finite.of_injective (fun x : H ↦ (⟨x.val, hs x⟩ : {p : S ⟶ D // p ^ 2 = 1}))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun p : {p : S ⟶ D // p ^ 2 = 1} ↦ p.val) h)),
    fun x ↦ Subtype.ext (hs x)⟩

private theorem diagonalValue_pos_of_mem_connectedComponent (m : L) {p : S ⟶ D}
    (hp : p ∈ connectedComponent (1 : S ⟶ D)) : 0 < diagonalValue L m p := by
  let f := diagonalValueHom L m
  have hf : Continuous f := continuous_diagonalValue L m
  have hpre : _root_.IsPreconnected (f '' connectedComponent (1 : S ⟶ D)) :=
    isPreconnected_connectedComponent.image _ hf.continuousOn
  have hone : (1 : ℝ) ∈ f '' connectedComponent (1 : S ⟶ D) :=
    ⟨1, mem_connectedComponent, map_one f⟩
  change 0 < f p
  by_contra! h
  have hz : (0 : ℝ) ∈ f '' connectedComponent (1 : S ⟶ D) :=
    hpre.Icc_subset ⟨p, hp, rfl⟩ hone ⟨h, zero_le_one⟩
  obtain ⟨q, _, hq⟩ := hz
  have he := f.map_mul q q⁻¹
  rw [mul_inv_cancel, map_one, hq, zero_mul] at he
  exact one_ne_zero he

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_contractible_identity_component :
    ContractibleSpace (connectedComponent (1 : S ⟶ D)) := by
  obtain ⟨q, hcont, hq⟩ := exists_diagonal_scale L
  let C := connectedComponent (1 : S ⟶ D)
  let e : C := ⟨1, mem_connectedComponent⟩
  have hzero (p : S ⟶ D) : q (0, p) = 1 := by
    apply diagonalPoint_ext L
    intro m
    change diagonalValue L m (q (0, p)) = diagonalValueHom L m 1
    rw [hq, zero_mul, Real.exp_zero, map_one]
  have hone (p : C) : q (1, p.val) = p.val := by
    apply diagonalPoint_ext L
    intro m
    rw [hq, one_mul, Real.exp_log (diagonalValue_pos_of_mem_connectedComponent L m p.property)]
  have hmem (t : ℝ) (p : C) : q (t, p.val) ∈ C := by
    have hc : Continuous (fun s : ℝ ↦ q (s, p.val)) :=
      hcont.comp (continuous_id.prodMk continuous_const)
    have ht := hc.mapsTo_connectedComponent 0
      (show t ∈ connectedComponent (0 : ℝ) by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
    rwa [hzero] at ht
  let H (z : unitInterval × C) : C := ⟨q (1 - (z.1 : ℝ), z.2.val), hmem _ _⟩
  have hH : Continuous H :=
    (hcont.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  apply (contractible_iff_id_nullhomotopic C).mpr
  refine ⟨e, ⟨⟨⟨H, hH⟩, ?_, ?_⟩⟩⟩
  · intro p
    apply Subtype.ext
    change q (1 - (0 : ℝ), p.val) = p.val
    rw [sub_zero, hone]
  · intro p
    apply Subtype.ext
    change q (1 - (1 : ℝ), p.val) = 1
    rw [sub_self, hzero]

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_exists_square_of_mem_connectedComponent
    {Idx : Type*} (b : Module.Basis Idx ℤ L) {p : S ⟶ D}
    (hp : p ∈ connectedComponent (1 : S ⟶ D)) : ∃ q : S ⟶ D, q ^ 2 = p := by
  let v (i : Idx) := diagonalValue L (b i) p
  have hv (i : Idx) : 0 < v i := diagonalValue_pos_of_mem_connectedComponent L (b i) hp
  let values (i : Idx) : Additive ℝˣ :=
    Additive.ofMul (Units.mk0 (Real.sqrt (v i)) (ne_of_gt (Real.sqrt_pos.2 (hv i))))
  let c : Multiplicative L →* ℝˣ := MonoidHom.toAdditive.symm (b.constr ℤ values).toAddMonoidHom
  let χ := (Units.map (Scheme.ΓSpecIso RR).inv.hom.toMonoidHom).comp c
  let q := (diagGroupPointsEquiv RR L S).symm χ
  have hc (i : Idx) : c (Multiplicative.ofAdd (b i)) = (values i).toMul :=
    congrArg Additive.toMul (b.constr_basis ℤ values i)
  have heval (i : Idx) : diagonalValue L (b i) q = Real.sqrt (v i) := by
    rw [diagonalValue_eq, Equiv.apply_symm_apply]
    change (Scheme.ΓSpecIso RR).hom
      ((Scheme.ΓSpecIso RR).inv (↑(c (Multiplicative.ofAdd (b i))) : ℝ)) = _
    rw [Iso.inv_hom_id_apply, hc]
    rfl
  refine ⟨q, diagonalPoint_ext_basis L b (fun i ↦ ?_)⟩
  change diagonalValueHom L (b i) (q ^ 2) = v i
  rw [map_pow]
  change diagonalValue L (b i) q ^ 2 = v i
  rw [heval, Real.sq_sqrt (hv i).le]

end Diagonalizable

variable (T : Grp (Over (Spec RR)))

local instance : GrpObj (T.X.left.asOver (Spec RR)) := T.grp

local instance : TopologicalSpace (S ⟶ T.X) := realPointsTopology T.X.left

set_option backward.isDefEq.respectTransparency false in
/-- A compact subgroup of the original real points of a split torus is finite
and each of its elements has square one.

Blueprint: tori.split_torus_scheme
-/
theorem compactSubgroup_finite_and_sq_eq_one
    (hT : IsSplitTorus ℝ T) (H : Subgroup (S ⟶ T.X)) [CompactSpace H] :
    Finite H ∧ ∀ x : H, x ^ 2 = 1 := by
  obtain ⟨L, hfree, ⟨e⟩⟩ := hT
  let f : (S ⟶ T.X) →* (S ⟶ diagGroupOver RR L) := ((yonedaGrp.map e.hom).app (op S)).hom
  have hi : Function.Injective f := by
    have : Mono e.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map e.hom))
    intro x y h
    exact (cancel_mono e.hom.hom.hom).mp h
  have hf : Continuous f := continuous_realPoints_postcomp (G := T.X.left)
    (H := (diagGroupOver RR L).left) e.hom.hom.hom
  let : CompactSpace (H.map f) := isCompact_iff_compactSpace.mp
    ((isCompact_iff_compactSpace.mpr ‹CompactSpace H›).image hf)
  have hmodule : L.obj.isModule = AddCommGroup.toIntModule (↑L : Type) := Subsingleton.elim _ _
  have hfree' := hmodule ▸ hfree
  have hfinite : Module.Finite ℤ L := inferInstance
  have hfinite' := hmodule ▸ hfinite
  obtain ⟨hfin, hsq⟩ := @diagSubgroup_finite_and_sq_eq_one L L.obj.isAddCommGroup
    hfree' hfinite' (H.map f) inferInstance
  refine ⟨Finite.of_injective (f.subgroupMap H) (fun _ _ h ↦
    Subtype.ext (hi (congrArg Subtype.val h))), fun x ↦ ?_⟩
  apply Subtype.ext
  apply hi
  have hx := congrArg (fun y : H.map f ↦ (y : S ⟶ diagGroupOver RR L))
    (hsq (f.subgroupMap H x))
  change (f x.val) ^ 2 = 1 at hx
  change f (x.val ^ 2) = f 1
  rw [map_pow, map_one]
  exact hx

set_option backward.isDefEq.respectTransparency false in
/-- A lattice basis identifies the square-one subgroup on the original real
points with a product of real sign groups. -/
def realPoints_subgroup_mulEquiv_signs {L Idx : Type} [AddCommGroup L] (b : Module.Basis Idx ℤ L)
    (e : T ≅ { X := diagGroupOver RR L, grp := diagGroupOver.instGrpObj RR L })
    (H : Subgroup (S ⟶ T.X)) (hH : ∀ p : S ⟶ T.X, p ∈ H ↔ p ^ 2 = 1) :
    H ≃* (Idx → rootsOfUnity 2 ℝ) := by
  let j : (S ⟶ T.X) ≃* (S ⟶ diagGroupOver RR L) :=
    ((yonedaGrp.mapIso e).app (op S)).groupIsoToMulEquiv
  have hsign (p : S ⟶ diagGroupOver RR L) : p ∈ H.map j.toMonoidHom ↔ p ^ 2 = 1 := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ((j.toMonoidHom.map_pow q 2).symm.trans
        ((congrArg j ((hH q).mp hq)).trans (map_one j)))
    · intro hp
      refine ⟨j.symm p, (hH _).mpr ?_, j.apply_symm_apply p⟩
      apply j.injective
      rw [map_pow, map_one, j.apply_symm_apply, hp]
  exact (j.subgroupMap H).trans (diagonalSubgroup_mulEquiv_signs L b _ hsign)

set_option backward.isDefEq.respectTransparency false in
/-- The real-point group of the original split torus is abelian.

Blueprint: tori.split_torus_scheme
-/
theorem realPoints_mul_comm (hT : IsSplitTorus ℝ T) (x y : S ⟶ T.X) : x * y = y * x := by
  obtain ⟨L, _, ⟨e⟩⟩ := hT
  let f : (S ⟶ T.X) →* (S ⟶ diagGroupOver RR L) := ((yonedaGrp.map e.hom).app (op S)).hom
  have hi : Function.Injective f := by
    have : Mono e.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map e.hom))
    intro p q h
    exact (cancel_mono e.hom.hom.hom).mp h
  apply hi
  rw [map_mul, map_mul]
  exact diagonalPoint_ext L (fun m ↦ by rw [diagonalValue_mul, diagonalValue_mul, mul_comm])

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms from an original split real torus to an affine scheme are determined
by their values on the squares of real points.

Blueprint: tori.split_torus_scheme
-/
theorem eq_of_comp_squareRealPoints (hT : IsSplitTorus ℝ T) {X : Over (Spec RR)}
    [IsAffine X.left] (f g : T.X ⟶ X)
    (h : ∀ p : S ⟶ T.X, (p ^ 2) ≫ f = (p ^ 2) ≫ g) : f = g := by
  obtain ⟨L, hfree, ⟨e⟩⟩ := hT
  let j := e.inv.hom.hom
  let : Epi j := inferInstanceAs (Epi ((Grp.forget _).map e.inv))
  apply (cancel_epi j).mp
  have hmodule : L.obj.isModule = AddCommGroup.toIntModule (↑L : Type) := Subsingleton.elim _ _
  apply @diagonal_ext_of_squares L L.obj.isAddCommGroup (hmodule ▸ hfree)
  intro p
  let q : (S ⟶ diagGroupOver RR L) →* (S ⟶ T.X) :=
    ((yonedaGrp.map e.inv).app (op S)).hom
  have hp : (p ^ 2) ≫ j = (p ≫ j) ^ 2 := q.map_pow p 2
  rw [← Category.assoc, ← Category.assoc, hp]
  exact h (p ≫ j)

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic formula for a fixed reflection determines its
cocharacter once the pairing with the root is two. -/
theorem cocharacter_eq_of_fixed_reflection_formula [IsAffine T.X.left]
    (s : T ⟶ T) (α : CharacterGroup RR T) (c d : CocharacterGroup RR T)
    (hpair : c.hom.hom ≫ α.hom.hom = (𝟙 (multiplicativeGroup RR)) ^ 2)
    (hc : s.hom.hom = (𝟙 T.X) * (α.hom.hom ≫ c.hom.hom)⁻¹)
    (hd : s.hom.hom = (𝟙 T.X) * (α.hom.hom ≫ d.hom.hom)⁻¹) : c = d := by
  have hcomp : α.hom.hom ≫ c.hom.hom = α.hom.hom ≫ d.hom.hom :=
    inv_injective (mul_left_cancel (hc.symm.trans hd))
  have hsquared : ((𝟙 (multiplicativeGroup RR)) ^ 2) ≫ c.hom.hom =
      ((𝟙 (multiplicativeGroup RR)) ^ 2) ≫ d.hom.hom := by
    calc
      _ = c.hom.hom ≫ (α.hom.hom ≫ c.hom.hom) := by rw [← hpair, Category.assoc]
      _ = _ := by rw [hcomp, ← Category.assoc, hpair]
  have hGm : IsSplitTorus ℝ (𝔾ₘ RR) :=
    ⟨FGModuleCat.of ℤ ℤ, inferInstance, ⟨Iso.refl _⟩⟩
  apply Grp.hom_ext
  apply eq_of_comp_squareRealPoints (𝔾ₘ RR) hGm
  intro p
  have hp := congrArg (fun f : (𝔾ₘ RR).X ⟶ T.X ↦ p ≫ f) hsquared
  have hid : p ≫ 𝟙 (multiplicativeGroup RR) = p := Category.comp_id _
  simpa only [← Category.assoc, MonObj.comp_pow, hid] using hp

set_option backward.isDefEq.respectTransparency false in
/-- A regular function on a split real torus vanishes if it vanishes on every
square of a real point. -/
theorem regular_eq_zero_of_eval_squareRealPoints (hT : IsSplitTorus ℝ T)
    (a : Γ(T.X.left, ⊤)) (h : ∀ p : S ⟶ T.X, realPointsEvaluation T.X.left (p ^ 2) a = 0) :
    a = 0 := by
  obtain ⟨L, hfree, ⟨e⟩⟩ := hT
  let j : diagGroupOver RR L ⟶ T.X := e.inv.hom.hom
  let j' := ((Over.forget (Spec RR)).mapIso ((Grp.forget (Over (Spec RR))).mapIso e.symm)).hom
  let : IsIso j'.op := inferInstance
  let : IsIso j.left.appTop := inferInstanceAs (IsIso (Scheme.Γ.map j'.op))
  let gammaIso := Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℝ L))
  suffices hz : gammaIso.hom (j.left.appTop a) = 0 by
    apply (ConcreteCategory.bijective_of_isIso j.left.appTop).1
    apply gammaIso.commRingCatIsoToRingEquiv.injective
    change gammaIso.hom (j.left.appTop a) = gammaIso.hom (j.left.appTop 0)
    simpa only [map_zero] using hz
  have hmodule : L.obj.isModule = AddCommGroup.toIntModule (↑L : Type) := Subsingleton.elim _ _
  apply @diagonalEvaluation_eq_zero_of_squares L L.obj.isAddCommGroup (hmodule ▸ hfree)
  intro p
  let q : (S ⟶ diagGroupOver RR L) →* (S ⟶ T.X) := ((yonedaGrp.map e.inv).app (op S)).hom
  have hp : (p ^ 2) ≫ j = (p ≫ j) ^ 2 := q.map_pow p 2
  change (Scheme.ΓSpecIso RR).hom
    ((p ^ 2).left.appTop (gammaIso.inv (gammaIso.hom (j.left.appTop a)))) = 0
  rw [Iso.hom_inv_id_apply]
  have hh := h (p ≫ j)
  rw [← hp] at hh
  simp only [realPointsEvaluation, Over.comp_left, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- Every square in the original split torus lies on a continuous one-parameter subgroup. -/
theorem square_exists_oneParameter (hT : IsSplitTorus ℝ T) (p : S ⟶ T.X) :
    ∃ γ : ℝ → (S ⟶ T.X), Continuous γ ∧ γ 0 = 1 ∧ γ 1 = p ^ 2 ∧
      ∀ s t, γ (s + t) = γ s * γ t := by
  obtain ⟨L, _, ⟨e⟩⟩ := hT
  let j : (S ⟶ T.X) ≃* (S ⟶ diagGroupOver RR L) :=
    ((yonedaGrp.mapIso e).app (op S)).groupIsoToMulEquiv
  obtain ⟨γ, hcont, hzero, hone, hadd⟩ := diagonal_square_exists_oneParameter L (j p)
  have hsymm : Continuous j.symm := continuous_realPoints_postcomp
    (G := (diagGroupOver RR L).left) (H := T.X.left) e.inv.hom.hom
  refine ⟨j.symm ∘ γ, hsymm.comp hcont, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, hzero, map_one]
  · simp only [Function.comp_apply, hone, map_pow, MulEquiv.symm_apply_apply]
  · intro s t
    simp only [Function.comp_apply, hadd, map_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The identity component of the real points of a split torus is the subgroup of squares.

Blueprint: tori.split_torus_scheme
-/
theorem mem_connectedComponent_one_iff_exists_square (hT : IsSplitTorus ℝ T) (p : S ⟶ T.X) :
    p ∈ connectedComponent (1 : S ⟶ T.X) ↔ ∃ q : S ⟶ T.X, q ^ 2 = p := by
  constructor
  · intro hp
    obtain ⟨L, hfree, ⟨e⟩⟩ := hT
    let j : (S ⟶ T.X) ≃* (S ⟶ diagGroupOver RR L) :=
      ((yonedaGrp.mapIso e).app (op S)).groupIsoToMulEquiv
    have hj : Continuous j := continuous_realPoints_postcomp (G := T.X.left)
      (H := (diagGroupOver RR L).left) e.hom.hom.hom
    have hp' := hj.mapsTo_connectedComponent (1 : S ⟶ T.X) hp
    rw [map_one] at hp'
    let : Module ℤ (↑L : Type) := AddCommGroup.toIntModule _
    let : Module.Free ℤ (↑L : Type) := by
      have hm : L.obj.isModule = AddCommGroup.toIntModule (↑L : Type) := Subsingleton.elim _ _
      exact (congrArg (fun m ↦ @Module.Free ℤ (↑L : Type) _ _ m) hm).mp hfree
    obtain ⟨q, hq⟩ := diagonal_exists_square_of_mem_connectedComponent L
      (Module.Free.chooseBasis ℤ (↑L : Type)) hp'
    exact ⟨j.symm q, by rw [← map_pow, hq, j.symm_apply_apply]⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨γ, hγ, hzero, hone, _⟩ := square_exists_oneParameter T hT q
    have h := hγ.mapsTo_connectedComponent (0 : ℝ)
      (show (1 : ℝ) ∈ connectedComponent 0 by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
    rwa [hzero, hone] at h

set_option backward.isDefEq.respectTransparency false in
/-- An element of the identity component of a split real torus whose square is one is the identity.

Blueprint: tori.split_torus_scheme
-/
theorem eq_one_of_mem_connectedComponent_one_and_sq_eq_one (hT : IsSplitTorus ℝ T)
    {p : S ⟶ T.X} (hp : p ∈ connectedComponent (1 : S ⟶ T.X)) (hsq : p ^ 2 = 1) : p = 1 := by
  obtain ⟨L, _, ⟨e⟩⟩ := hT
  let j : (S ⟶ T.X) ≃* (S ⟶ diagGroupOver RR L) :=
    ((yonedaGrp.mapIso e).app (op S)).groupIsoToMulEquiv
  have hj : Continuous j := continuous_realPoints_postcomp (G := T.X.left)
    (H := (diagGroupOver RR L).left) e.hom.hom.hom
  have hp' := hj.mapsTo_connectedComponent (1 : S ⟶ T.X) hp
  rw [map_one] at hp'
  apply j.injective
  rw [map_one]
  apply diagonalPoint_ext L
  intro m
  let f := diagonalValueHom L m
  change f (j p) = f 1
  rw [map_one]
  have hs : f (j p) ^ 2 = 1 := by rw [← map_pow, ← map_pow, hsq, map_one, map_one]
  exact (sq_eq_one_iff.mp hs).resolve_right
    (fun h ↦ (not_lt_of_ge (show (-1 : ℝ) ≤ 0 by norm_num))
      (h ▸ diagonalValue_pos_of_mem_connectedComponent L m hp'))

set_option backward.isDefEq.respectTransparency false in
/-- The identity component of the real points of a split torus is simply
connected.

Blueprint: tori.split_torus_scheme
-/
theorem simplyConnectedSpace_connectedComponent_one (hT : IsSplitTorus ℝ T) :
    SimplyConnectedSpace (connectedComponent (1 : S ⟶ T.X)) := by
  obtain ⟨L, _, ⟨e⟩⟩ := hT
  let D := diagGroupOver RR L
  let j : (S ⟶ T.X) ≃* (S ⟶ D) :=
    ((yonedaGrp.mapIso e).app (op S)).groupIsoToMulEquiv
  have hj : Continuous j := continuous_realPoints_postcomp (G := T.X.left)
    (H := D.left) e.hom.hom.hom
  have hk : Continuous j.symm := continuous_realPoints_postcomp (G := D.left)
    (H := T.X.left) e.inv.hom.hom
  let C := connectedComponent (1 : S ⟶ T.X)
  let C' := connectedComponent (1 : S ⟶ D)
  have hjC (p : C) : j p.val ∈ C' := by
    have h := hj.mapsTo_connectedComponent 1 p.property
    rwa [map_one] at h
  have hkC (p : C') : j.symm p.val ∈ C := by
    have h := hk.mapsTo_connectedComponent 1 p.property
    rwa [map_one] at h
  let i : C ≃ₜ C' := {
    toFun := fun p ↦ ⟨j p.val, hjC p⟩
    invFun := fun p ↦ ⟨j.symm p.val, hkC p⟩
    left_inv := fun p ↦ Subtype.ext (j.symm_apply_apply p.val)
    right_inv := fun p ↦ Subtype.ext (j.apply_symm_apply p.val)
    continuous_toFun := (hj.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (hk.comp continuous_subtype_val).subtype_mk _ }
  let : ContractibleSpace C' := diagonal_contractible_identity_component L
  let : ContractibleSpace C := i.contractibleSpace
  exact SimplyConnectedSpace.ofContractible C

set_option backward.isDefEq.respectTransparency false in
/-- A vector whose orbit under the original split torus has regular coefficients
is a finite sum of weight vectors for algebraic characters of the original torus. -/
theorem exists_character_weight_sum (hT : IsSplitTorus ℝ T)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (r : (S ⟶ T.X) →* Module.End ℝ V) (x : V)
    (hreg : ∀ ℓ : V →ₗ[ℝ] ℝ, ∃ a : Γ(T.X.left, ⊤), ∀ p : S ⟶ T.X,
      realPointsEvaluation T.X.left p a = ℓ (r p x)) :
    ∃ (n : ℕ) (χ : Fin n → CharacterGroup RR T) (w : Fin n → V), x = ∑ i, w i ∧
      ∀ i p, r p (w i) = realPointsEvaluation T.X.left p (characterCoordinate RR (χ i)) • w i := by
  obtain ⟨L, hfree, ⟨e⟩⟩ := hT
  let D := diagGroupOver RR L
  let C := AddMonoidAlgebra ℝ L
  let j : (S ⟶ T.X) ≃* (S ⟶ D) :=
    ((yonedaGrp.mapIso e).app (op S)).groupIsoToMulEquiv
  let r' := r.comp j.symm.toMonoidHom
  have hreg' (ℓ : V →ₗ[ℝ] ℝ) : ∃ a : C, ∀ p : S ⟶ D,
      diagonalEvaluation L p a = ℓ (r' p x) := by
    obtain ⟨u, hu⟩ := hreg ℓ
    let v : Γ(D.left, ⊤) := e.inv.hom.hom.left.appTop u
    refine ⟨(Scheme.ΓSpecIso (.of C)).hom v, fun p ↦ ?_⟩
    have he : diagonalEvaluation L p ((Scheme.ΓSpecIso (.of C)).hom v) =
        realPointsEvaluation D.left p v := by
      change (Scheme.ΓSpecIso RR).hom (p.left.appTop
        ((Scheme.ΓSpecIso (.of C)).inv ((Scheme.ΓSpecIso (.of C)).hom v))) = _
      rw [Iso.hom_inv_id_apply]
      rfl
    exact he.trans ((realPointsEvaluation_postcomp (G := D.left) (H := T.X.left)
      e.inv.hom.hom p u).symm.trans (hu (j.symm p)))
  have hmodule : L.obj.isModule = AddCommGroup.toIntModule (↑L : Type) := Subsingleton.elim _ _
  obtain ⟨s, w, hx, hw⟩ := @diagonal_exists_weight_sum L L.obj.isAddCommGroup (hmodule ▸ hfree)
    V _ _ _ r' x hreg'
  let k := (Fintype.equivFin s).symm
  let u (i : Fin (Fintype.card s)) : Γ(D.left, ⊤) :=
    (Scheme.ΓSpecIso (.of C)).inv (AddMonoidAlgebra.single (k i : L) 1)
  let g : T.X ⟶ D := e.hom.hom.hom
  let χ (i : Fin (Fintype.card s)) : CharacterGroup RR T :=
    e.hom ≫ diagonalMonomialCharacter RR L (k i : L)
  refine ⟨Fintype.card s, χ, fun i ↦ w (k i), hx.trans (Equiv.sum_comp k w).symm, fun i p ↦ ?_⟩
  have h := hw (k i) (j p)
  change r (j.symm (j p)) (w (k i)) = diagonalValue L (k i) (j p) • w (k i) at h
  rw [MulEquiv.symm_apply_apply] at h
  have he := realPointsEvaluation_postcomp (G := T.X.left) (H := D.left) g p (u i)
  change diagonalValue L (k i) (j p) = _ at he
  have hχ : characterCoordinate RR (χ i) = g.left.appTop (u i) := by
    change (g ≫ (diagonalMonomialCharacter RR L (k i : L)).hom.hom).left.appTop _ = _
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change g.left.appTop (characterCoordinate RR (diagonalMonomialCharacter RR L (k i : L))) = _
    exact congrArg (fun z : Γ(D.left, ⊤) ↦ g.left.appTop z)
      (characterCoordinate_diagonalMonomialCharacter RR L (k i : L))
  rw [hχ]
  exact h.trans (congrArg (fun z : ℝ ↦ z • w (k i)) he)

/-- A vector whose orbit under the original split torus has regular coefficients
is a finite sum of weight vectors for regular lattice monomials. -/
theorem exists_regular_weight_sum (hT : IsSplitTorus ℝ T)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (r : (S ⟶ T.X) →* Module.End ℝ V) (x : V)
    (hreg : ∀ ℓ : V →ₗ[ℝ] ℝ, ∃ a : Γ(T.X.left, ⊤), ∀ p : S ⟶ T.X,
      realPointsEvaluation T.X.left p a = ℓ (r p x)) :
    ∃ (n : ℕ) (b : Fin n → Γ(T.X.left, ⊤)) (w : Fin n → V), x = ∑ i, w i ∧
      ∀ i p, r p (w i) = realPointsEvaluation T.X.left p (b i) • w i := by
  obtain ⟨n, χ, w, hx, hw⟩ := exists_character_weight_sum T hT r x hreg
  exact ⟨n, fun i ↦ characterCoordinate RR (χ i), w, hx, hw⟩

end Langlands.Tori
