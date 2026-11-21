import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactDifferential
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Reconstruction from the evaluation of the compact induction differential

The prescribed evaluation at the identity determines all evaluations by
compact covariance. Compact Frobenius reciprocity gives smooth compact
finiteness through a finite-dimensional tensor product.

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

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

section Reconstruction

variable {E H C K A V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group C] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
  (i : C →* K) (ρ : Representation ℂ C V) (α : Representation ℂ K A)

private abbrev inducedPart := smoothLocallyFinitePart I (coind i ρ)

variable (D : A →ₗ[ℂ] (inducedPart (I := I) i ρ).toSubmodule →ₗ[ℂ] V)

private def reconstructedFunction
    (hD : ∀ c X f, D (α (i c) X) ((inducedPart (I := I) i ρ).toRepresentation (i c) f) =
      ρ c (D X f)) (X : A) (f : (inducedPart (I := I) i ρ).toSubmodule) :
    coindV i ρ :=
  ⟨fun k ↦ D (α k X) ((inducedPart (I := I) i ρ).toRepresentation k f), fun c k ↦ by
    change D (α (i c * k) X) ((inducedPart (I := I) i ρ).toRepresentation (i c * k) f) =
      ρ c (D (α k X) ((inducedPart (I := I) i ρ).toRepresentation k f))
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact hD c _ _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem reconstructedFunction_mem
    (hA : Module.Finite ℂ A) (hα : IsSmoothFiniteRepresentation (I := I) hA α)
    (hD : ∀ c X f, D (α (i c) X) ((inducedPart (I := I) i ρ).toRepresentation (i c) f) =
      ρ c (D X f)) (X : A) (f : (inducedPart (I := I) i ρ).toSubmodule) :
    reconstructedFunction i ρ α D hD X f ∈ inducedPart (I := I) i ρ := by
  obtain ⟨S, hf, hS, hs⟩ :=
    isSmoothLocallyFinite_smoothLocallyFinitePart (I := I) (coind i ρ) f
  let : AddCommGroup S.toSubmodule :=
    Submodule.addCommGroup (R := ℂ) (M := (inducedPart (I := I) i ρ).toSubmodule) S.toSubmodule
  let E := α.tprod S.toRepresentation
  obtain ⟨hE, hsm⟩ := isSmoothFiniteRepresentation_tprod (W := S.toSubmodule)
    α S.toRepresentation hA hS hα hs
  let L : A ⊗[ℂ] S.toSubmodule →ₗ[ℂ] V :=
    TensorProduct.lift ((LinearMap.lcomp ℂ V S.toSubmodule.subtype).comp D)
  let a : IntertwiningMap (E.comp i) ρ :=
    ⟨L, fun c ↦ by
      apply TensorProduct.ext'
      intro Y w
      change L (α (i c) Y ⊗ₜ[ℂ] S.toRepresentation (i c) w) =
        ρ c (L (Y ⊗ₜ[ℂ] w))
      simp only [L, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lcomp_apply]
      exact hD c Y (w : (inducedPart (I := I) i ρ).toSubmodule)⟩
  let b := (coinducedIntertwiningEquiv i E ρ).symm a
  let w : S.toSubmodule := ⟨f, hf⟩
  have he : b (X ⊗ₜ[ℂ] w) = reconstructedFunction i ρ α D hD X f := by
    apply Subtype.ext
    funext k
    change L (α k X ⊗ₜ[ℂ] S.toRepresentation k w) =
      D (α k X) ((inducedPart (I := I) i ρ).toRepresentation k f)
    simp only [L, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lcomp_apply]
    rfl
  rw [← he]
  exact ⟨b.range, ⟨X ⊗ₜ[ℂ] w, rfl⟩, isSmoothFiniteRepresentation_intertwiningMap_range hE hsm b⟩

/-- A linear evaluation at the identity which is covariant under the
compact intersection reconstructs a linear operator on the smooth
compact-finite induced functions for every vector in the adjoint
representation. The formula uses only the specified compact actions.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
def parabolicCompactActionOfEvaluation
    (hA : Module.Finite ℂ A) (hα : IsSmoothFiniteRepresentation (I := I) hA α)
    (hD : ∀ c X f, D (α (i c) X) ((inducedPart (I := I) i ρ).toRepresentation (i c) f) =
      ρ c (D X f)) :
    A →ₗ[ℂ] Module.End ℂ (inducedPart (I := I) i ρ).toSubmodule where
  toFun X :=
    { toFun := fun f ↦ ⟨reconstructedFunction i ρ α D hD X f,
        reconstructedFunction_mem i ρ α D hA hα hD X f⟩
      map_add' f g := by
        apply Subtype.ext
        apply Subtype.ext
        funext k
        change D (α k X) ((inducedPart (I := I) i ρ).toRepresentation k (f + g)) =
          D (α k X) ((inducedPart (I := I) i ρ).toRepresentation k f) +
          D (α k X) ((inducedPart (I := I) i ρ).toRepresentation k g)
        simp only [map_add]
      map_smul' r f := by
        apply Subtype.ext
        apply Subtype.ext
        funext k
        change D (α k X) ((inducedPart (I := I) i ρ).toRepresentation k (r • f)) =
          r • D (α k X) ((inducedPart (I := I) i ρ).toRepresentation k f)
        simp only [map_smul] }
  map_add' X Y := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change D (α k (X + Y)) ((inducedPart (I := I) i ρ).toRepresentation k f) =
      D (α k X) ((inducedPart (I := I) i ρ).toRepresentation k f) +
      D (α k Y) ((inducedPart (I := I) i ρ).toRepresentation k f)
    simp only [map_add, LinearMap.add_apply]
  map_smul' r X := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change D (α k (r • X)) ((inducedPart (I := I) i ρ).toRepresentation k f) =
      r • D (α k X) ((inducedPart (I := I) i ρ).toRepresentation k f)
    simp only [map_smul, LinearMap.smul_apply]

/-- The reconstructed operator has the prescribed value at each compact
group element.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem parabolicCompactActionOfEvaluation_apply
    (hA : Module.Finite ℂ A) (hα : IsSmoothFiniteRepresentation (I := I) hA α)
    (hD : ∀ c X f, D (α (i c) X) ((inducedPart (I := I) i ρ).toRepresentation (i c) f) =
      ρ c (D X f)) (X : A) (f : (inducedPart (I := I) i ρ).toSubmodule) (k : K) :
    (parabolicCompactActionOfEvaluation i ρ α D hA hα hD X f).val.val k =
      D (α k X) ((inducedPart (I := I) i ρ).toRepresentation k f) := rfl

/-- The reconstructed operators satisfy covariance under the full
compact group.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem parabolicCompactActionOfEvaluation_covariant
    (hA : Module.Finite ℂ A) (hα : IsSmoothFiniteRepresentation (I := I) hA α)
    (hD : ∀ c X f, D (α (i c) X) ((inducedPart (I := I) i ρ).toRepresentation (i c) f) =
      ρ c (D X f)) (k : K) (X : A) (f : (inducedPart (I := I) i ρ).toSubmodule) :
    let π := (inducedPart (I := I) i ρ).toRepresentation
    let op := parabolicCompactActionOfEvaluation i ρ α D hA hα hD
    π k (op X f) = op (α k X) (π k f) := by
  intro π op
  apply Subtype.ext
  apply Subtype.ext
  funext l
  change D (α (l * k) X) (π (l * k) f) = D (α l (α k X)) (π l (π k f))
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]

end Reconstruction

section CompactDirections

variable {E H C K A V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group C] [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
  (i : C →* K) (ρ : Representation ℂ C V) (α : Representation ℂ K A)
  (D : A →ₗ[ℂ] (inducedPart (I := I) i ρ).toSubmodule →ₗ[ℂ] V)

/-- Agreement with the differentiated compact action at the identity
implies agreement at every compact group element, provided the compact
tangent inclusion intertwines the adjoint actions.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem parabolicCompactActionOfEvaluation_compact
    (hA : Module.Finite ℂ A) (hα : IsSmoothFiniteRepresentation (I := I) hA α)
    (hD : ∀ c X f, D (α (i c) X) ((inducedPart (I := I) i ρ).toRepresentation (i c) f) =
      ρ c (D X f)) (b : GroupLieAlgebra I K →ₗ[ℝ] A)
    (hb : ∀ k X, α k (b X) = b (LieGroups.lieAdjoint (I := I) k X))
    (he : ∀ X f, D (b X) f =
      (smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I)
        (coind i ρ)) X f).val.val 1)
    (X : GroupLieAlgebra I K) :
    parabolicCompactActionOfEvaluation i ρ α D hA hα hD (b X) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I)
        (coind i ρ)) X := by
  let h := isSmoothLocallyFinite_smoothLocallyFinitePart (I := I) (coind i ρ)
  let π := (inducedPart (I := I) i ρ).toRepresentation
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change D (α k (b X)) (π k f) = (smoothLocallyFiniteDifferential h X f).val.val k
  rw [hb, he, ← smoothLocallyFiniteDifferential_adjoint h k X f]
  change (smoothLocallyFiniteDifferential h X f).val.val (1 * k) =
    (smoothLocallyFiniteDifferential h X f).val.val k
  rw [one_mul]

end CompactDirections

end Langlands.RealCoveringGroups
