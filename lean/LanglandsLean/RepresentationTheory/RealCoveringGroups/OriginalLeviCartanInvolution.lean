import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan

/-! # The restricted Cartan involution of the imaginary-parameter Levi -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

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

end Langlands.RealCoveringGroups
