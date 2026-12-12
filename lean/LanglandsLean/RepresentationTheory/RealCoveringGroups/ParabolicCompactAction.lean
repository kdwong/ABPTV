import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Smooth tensor products of finite-dimensional compact representations -/

noncomputable section

open Module Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance parabolicCompactActionModuleReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X

local instance parabolicCompactActionScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

section TensorProduct

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The tensor product of two smooth finite-dimensional representations
is smooth and finite dimensional for the diagonal action.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem isSmoothFiniteRepresentation_tprod
    (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ) :
    ∃ h : Module.Finite ℂ (V ⊗[ℂ] W),
      IsSmoothFiniteRepresentation (I := I) h (ρ.tprod τ) := by
  let := hV
  let := hW
  let h : Module.Finite ℂ (V ⊗[ℂ] W) := inferInstance
  let := h
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  let e := (b.tensorProduct c).equivFun
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff⟩
  refine ⟨h, (isSmoothFiniteRepresentation_iff_contMDiff h (ρ.tprod τ) e).mpr ?_⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact contMDiff_const
  | add x y hx hy =>
    have he : (fun k ↦ e ((ρ.tprod τ) k (x + y))) =
        (fun k ↦ e ((ρ.tprod τ) k x)) + (fun k ↦ e ((ρ.tprod τ) k y)) := by
      funext k
      simp only [map_add, Pi.add_apply]
    rw [he]
    exact hx.add hy
  | tmul v w =>
    apply contMDiff_pi_space.mpr
    rintro ⟨i, j⟩
    have hv := contMDiff_linearMap_finite_orbit hV ρ hρ (b.coord i) v
    have hw := contMDiff_linearMap_finite_orbit hW τ hτ (c.coord j) w
    have he : (fun k : K ↦ e ((ρ.tprod τ) k (v ⊗ₜ[ℂ] w)) (i, j)) =
        (fun k ↦ c.coord j (τ k w)) * (fun k ↦ b.coord i (ρ k v)) := by
      funext k
      simp [e, Basis.equivFun_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
        Representation.tprod_apply, TensorProduct.map_tmul]
    rw [he]
    exact hw.mul hv

end TensorProduct

end Langlands.RealCoveringGroups
