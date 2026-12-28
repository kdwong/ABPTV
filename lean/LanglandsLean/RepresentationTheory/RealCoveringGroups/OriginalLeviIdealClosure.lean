import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ImaginaryLeviCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanDerivedIdealClosure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanRoots

/-! # Algebraic closure of a derived ideal -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open LieAlgebra LieModule

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The ambient Cartan involution restricts through the Levi differential. Its
intrinsic derived Cartan form is positive definite, and the Levi has central
solvable radical.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_cartanInvolution_data_imaginaryParameterLevi
    {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [LieRing J] [LieAlgebra ℝ J] [FiniteDimensional ℝ J]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (ν : a →ₗ[ℝ] ℂ)
    (d : J →ₗ⁅ℝ⁆ L) (hdi : Function.Injective d)
    (hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (hθa : ∀ x : a, θ (x : L) = -(x : L)) :
    ∃ θJ : J ≃ₗ⁅ℝ⁆ J, (∀ x, d (θJ x) = θ (d x)) ∧
      Function.Involutive θJ ∧
      (cartanForm (derivedLieEquiv θJ)).toQuadraticMap.PosDef ∧ HasCentralRadical ℝ J := by
  let H := imaginaryParameterElement a ν
  have hθmem (x : J) : θ (d x) ∈ d.range := by
    have hx : d x ∈ d.toLinearMap.range := ⟨x, rfl⟩
    rw [hd] at hx
    change ⁅(H : L), d x⁆ = 0 at hx
    change θ (d x) ∈ d.toLinearMap.range
    rw [hd]
    change ⁅(H : L), θ (d x)⁆ = 0
    have he := congrArg θ hx
    rw [θ.map_lie, hθa H, neg_lie, map_zero] at he
    exact neg_eq_zero.mp he
  let f : J →ₗ⁅ℝ⁆ d.range :=
    { toFun := fun x ↦ ⟨θ (d x), hθmem x⟩
      map_add' := fun x y ↦ Subtype.ext ((congrArg θ (d.map_add x y)).trans (θ.map_add _ _))
      map_smul' := fun r x ↦ Subtype.ext ((congrArg θ (d.map_smul r x)).trans (θ.map_smul _ _))
      map_lie' := fun {x y} ↦ Subtype.ext ((congrArg θ (d.map_lie x y)).trans (θ.map_lie _ _)) }
  let e := LieEquiv.ofInjective d hdi
  let T := e.symm.toLieHom.comp f
  have hT (x : J) : d (T x) = θ (d x) :=
    congrArg Subtype.val (e.apply_symm_apply (f x))
  have hTi : Function.Involutive T := by
    intro x
    apply hdi
    rw [hT, hT, hθ.1]
  let θJ := LieEquiv.ofBijective T hTi.bijective
  let B := cartanForm θ
  have hs := cartanForm_isSymm θ hθ.1
  have hp (x : J) (hx : x ≠ 0) : 0 < B (d x) (d x) :=
    hθ.2 (d x) (fun hz ↦ hx (hdi (hz.trans d.map_zero.symm)))
  let q : InnerProductSpace.Core ℝ J :=
    { inner := fun x y ↦ B (d x) (d y)
      conj_inner_symm := fun x y ↦ hs.eq _ _
      re_inner_nonneg := fun x ↦ by
        change 0 ≤ B (d x) (d x)
        by_cases hx : x = 0
        · simp [hx]
        · exact (hp x hx).le
      add_left := fun x y z ↦ by
        rw [show d (x + y) = d x + d y from d.map_add x y, map_add, LinearMap.add_apply]
      smul_left := fun x y r ↦ by
        change B (d (r • x)) (d y) = r * B (d x) (d y)
        rw [show d (r • x) = r • d x from d.map_smul r x, map_smul,
          LinearMap.smul_apply, smul_eq_mul]
      definite := fun x hx ↦ by
        by_contra hn
        exact (ne_of_gt (hp x hn)) hx }
  have hpos : (cartanForm (derivedLieEquiv θJ)).toQuadraticMap.PosDef := by
    apply posDef_derived_cartanForm_of_inner θJ q
    intro x y z
    change -killingForm ℝ L (d ⁅x, y⁆) (θ (d z)) =
      -killingForm ℝ L (d y) (θ (d ⁅-T x, z⁆))
    rw [d.map_lie, d.map_lie, show d (-T x) = -d (T x) from map_neg d (T x),
      hT, θ.map_lie, show θ (-(θ (d x))) = -(θ (θ (d x))) from map_neg θ (θ (d x)),
      hθ.1, neg_lie]
    have h := LieModule.traceForm_apply_lie_apply' ℝ L L (d x) (d y) (θ (d z))
    simpa only [map_neg, LinearMap.neg_apply] using congrArg Neg.neg h
  exact ⟨θJ, hT, hTi, hpos, hasCentralRadical_of_posDef_derived_cartanForm θJ hpos⟩

end

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori LieGroups Matrix
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

open scoped RealGroupPoints


attribute [local instance] LieRing.ofAssociativeRing

open LieAlgebra LieModule

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- A derived ideal has an algebraic closure with the prescribed Lie algebra
when a split torus contains the central directions of the ambient Lie algebra.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_derivedIdealClosure_of_splitTorus
    (M A : Grp (Over (Spec R))) [IsAffine M.X.left] [Smooth M.X.hom]
    [FiniteDimensional ℝ (Tangent M)] [HasCentralRadical ℝ (Tangent M)]
    [IsAffine A.X.left] [Smooth A.X.hom] (hA : IsSplitTorus ℝ A) (k : A ⟶ M)
    (hcenter : (center ℝ (Tangent M)).toSubmodule ≤
      (homLieDifferential (I := Chart A) (J := Chart M) (realGroupHom k)).toLinearMap.range)
    (I : LieIdeal ℝ (derivedSeries ℝ (Tangent M) 1)) :
    let D := derivedSeries ℝ (Tangent M) 1
    let j := D.incl.comp I.incl
    ∃ (Q : Grp (Over (Spec R))) (i : Q ⟶ M) (hQa : IsAffine Q.X.left)
      (hQs : Smooth Q.X.hom),
      IsClosedImmersion i.hom.hom.left ∧ GeometricallyConnected Q.X.hom ∧
      letI := hQa
      letI := hQs
      ∃ e : Tangent Q ≃ₗ⁅ℝ⁆ I,
        (∀ X, j (e X) = homLieDifferential (I := Chart Q) (J := Chart M) (realGroupHom i) X) ∧
        ∀ b : Γ(M.X.left, ⊤), i.hom.hom.left.appTop b = 0 ↔
          ∀ x ∈ lieSubalgebraSubgroup j.range, realPointsEvaluation M.X.left x b = 0 := by
  intro D j
  let B := j.range
  obtain ⟨Q, i, hQa, hQs, hi, hQc, hLower, hvan⟩ :=
    exists_realSubgroupClosure_lieSubalgebra_le_differential M B
  let := hQa
  let := hQs
  let q := homLieDifferential (I := Chart Q) (J := Chart M) (realGroupHom i)
  let : LieAlgebra.IsKilling ℝ D := isKilling_derivedSeries
  have hRange : q.toLinearMap.range ≤ B.toSubmodule := by
    intro X hX
    have hUpper : X ∈ (LieAlgebra.center ℝ (Tangent M)).toSubmodule ⊔ B.toSubmodule := by
      obtain ⟨Z, rfl⟩ := hX
      have hBmap : I.toLieSubalgebra.map D.incl = B := by
        ext x
        exact ⟨fun ⟨y, hy, e⟩ ↦ ⟨⟨y, hy⟩, e⟩, fun ⟨y, e⟩ ↦ ⟨y.val, y.property, e⟩⟩
      rw [← hBmap]
      refine mem_center_sup_derivedIdeal_of_lie_killingCompl_eq_zero I (q Z) fun Y ↦ ?_
      apply lie_eq_zero_of_mem_realSubgroupClosure_differential M Q i B hvan
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      have hdisj : Disjoint I I.killingCompl := I.isCompl_killingCompl.disjoint
      have hz : ⁅Y.val, y⁆ ∈ I ⊓ I.killingCompl :=
        ⟨lie_mem_right ℝ D I Y.val y hy, lie_mem_left ℝ D I.killingCompl Y.val y Y.property⟩
      rw [hdisj.eq_bot] at hz
      exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hz)
    obtain ⟨Z, hZ, Y, hY, hsum⟩ := Submodule.mem_sup.mp hUpper
    have hz : Z = 0 := by
      by_contra hne
      obtain ⟨z, hz⟩ := hcenter hZ
      obtain ⟨f, hf, hfZ⟩ := exists_regularFunction_vanishing_derived_of_central_mem_splitTorus
        M A hA k Z hZ hne z hz
      have hB (x : RP M) (hx : x ∈ lieSubalgebraSubgroup B) :
          realPointsEvaluation M.X.left x f = 0 := by
        apply hf x
        apply lieSubalgebraSubgroup_mono (T := D.toLieSubalgebra) ?_ hx
        rintro _ ⟨v, rfl⟩
        exact v.val.property
      let δ := mvfderiv (Chart M) (fun x : RP M ↦ realPointsEvaluation M.X.left x f) 1
      have hδ (W : Tangent M) (hW : W ∈ q.toLinearMap.range) : δ W = 0 := by
        obtain ⟨w, rfl⟩ := hW
        exact mvfderiv_eval_eq_zero_on_realSubgroupClosure_differential M Q i B hvan f hB w
      have h := hδ X hX
      rw [← hsum, map_add, hδ Y (hLower hY), add_zero] at h
      exact hfZ h
    rw [hz, zero_add] at hsum
    exact hsum ▸ hY
  let dq := homLieHom (realGroupHom i) (realGroupHom_smooth i)
  let g := i.hom.hom.left
  let : g.IsOver (Spec R) := ⟨i.hom.hom.w⟩
  let : IsMonHom (g.asOver (Spec R)) := inferInstanceAs (IsMonHom i.hom.hom)
  let : IsClosedImmersion g := hi
  have hdi : Function.Injective dq := injective_mfderiv_realPointsMap_one Q.X.left g
  have hji : Function.Injective j := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hr : dq.range = j.range :=
    LieSubalgebra.toSubmodule_injective (le_antisymm hRange hLower)
  let c := LieEquiv.ofEq dq.range j.range
    (congrArg (fun T : LieSubalgebra ℝ (Tangent M) ↦ (T : Set (Tangent M))) hr)
  let e := (dq.equivRangeOfInjective hdi).trans (c.trans (j.equivRangeOfInjective hji).symm)
  refine ⟨Q, i, hQa, hQs, hi, hQc, e, fun X ↦ ?_, hvan⟩
  change j (e X) = dq X
  exact congrArg Subtype.val ((j.equivRangeOfInjective hji).apply_symm_apply (c (dq.equivRangeOfInjective hdi X)))

end Langlands.RealCoveringGroups
