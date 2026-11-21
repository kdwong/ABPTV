import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteTensorProductDifferential

/-!
# The mixed commutator in the compact realization

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance compactMixedModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance compactMixedScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V]

section Bilinear

variable {A W : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup W] [Module ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- Differentiation of an equivariant complex bilinear map from a smooth
finite representation and a smooth locally finite representation obeys
the product rule on the original representation spaces.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem smoothLocallyFiniteDifferential_bilinear
    (α : Representation ℂ K A) (π : Representation ℂ K W) (τ : Representation ℂ K V)
    (hA : Module.Finite ℂ A) (hα : IsSmoothFiniteRepresentation (I := I) hA α)
    (hπ : IsSmoothLocallyFinite (I := I) π) (hτ : IsSmoothLocallyFinite (I := I) τ)
    (L : A →ₗ[ℂ] W →ₗ[ℂ] V) (hL : ∀ k X f, τ k (L X f) = L (α k X) (π k f))
    (Z : GroupLieAlgebra I K) (X : A) (f : W) :
    smoothLocallyFiniteDifferential hτ Z (L X f) =
      L (finiteRepresentationDifferential hA α hα Z X) f +
        L X (smoothLocallyFiniteDifferential hπ Z f) := by
  obtain ⟨S, hf, hS, hs⟩ := hπ f
  let : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) (M := W) S.toSubmodule
  let x : S.toSubmodule := ⟨f, hf⟩
  let σ := S.toRepresentation
  obtain ⟨hT, ht⟩ := isSmoothFiniteRepresentation_tprod (W := S.toSubmodule) α σ hA hS hα hs
  let B₀ : A ⊗[ℂ] S.toSubmodule →ₗ[ℂ] V :=
    TensorProduct.lift ((LinearMap.lcomp ℂ V S.toSubmodule.subtype).comp L)
  let B : (α.tprod σ).IntertwiningMap τ :=
    ⟨B₀, fun k ↦ by
      apply TensorProduct.ext'
      intro Y y
      change B₀ (α k Y ⊗ₜ[ℂ] σ k y) = τ k (B₀ (Y ⊗ₜ[ℂ] y))
      simp only [B₀, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lcomp_apply]
      exact (hL k Y (y : W)).symm⟩
  have hd := smoothLocallyFiniteDifferential_natural_of_finite hT ht hτ B Z (X ⊗ₜ[ℂ] x)
  rw [finiteRepresentationDifferential_tprod_tmul α σ hA hS hT hα hs ht] at hd
  have hB (Y : A) (y : S.toSubmodule) : B (Y ⊗ₜ[ℂ] y) = L Y (y : W) := rfl
  simp only [map_add, hB] at hd
  change smoothLocallyFiniteDifferential hτ Z (L X (x : W)) =
    L (finiteRepresentationDifferential hA α hα Z X) (x : W) +
      L X (smoothLocallyFiniteDifferential hπ Z (x : W))
  rw [smoothLocallyFiniteDifferential_apply_of_mem hπ S hS hs]
  exact hd.symm

end Bilinear

section CompactRealization

variable {C A : Type*} [Group C] [LieGroup I ∞ K] [LieRing A] [Module ℂ A]
  (i : C →* K) (ρ : Representation ℂ C V) (α : Representation ℂ K A)

private abbrev inducedPart := smoothLocallyFinitePart I (coind i ρ)

set_option backward.isDefEq.respectTransparency false in
/-- For the compact realization, differentiating compact covariance
gives the mixed commutator when the differential of the adjoint action
is bracket with the compact tangent vector.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem parabolicCompactActionOfEvaluation_mixed
    (D : A →ₗ[ℂ] (inducedPart (I := I) i ρ).toSubmodule →ₗ[ℂ] V)
    (hA : Module.Finite ℂ A) (hα : IsSmoothFiniteRepresentation (I := I) hA α)
    (hD : ∀ c X f, D (α (i c) X) ((inducedPart (I := I) i ρ).toRepresentation (i c) f) =
      ρ c (D X f)) (b : GroupLieAlgebra I K →ₗ[ℝ] A)
    (hb : ∀ k X, α k (b X) = b (LieGroups.lieAdjoint (I := I) k X))
    (he : ∀ X f, D (b X) f =
      (smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I)
        (coind i ρ)) X f).val.val 1)
    (ha : ∀ Z X, finiteRepresentationDifferential hA α hα Z X = ⁅b Z, X⁆) :
    let W := (inducedPart (I := I) i ρ).toSubmodule
    let _ : AddCommGroup W := Submodule.addCommGroup (R := ℂ) (M := coindV i ρ) W
    let T := parabolicCompactActionOfEvaluation i ρ α D hA hα hD
    ∀ Z X (f : W), T ⁅b Z, X⁆ f = T (b Z) (T X f) - T X (T (b Z) f) := by
  intro W _ T Z X f
  let π := (inducedPart (I := I) i ρ).toRepresentation
  let hπ := isSmoothLocallyFinite_smoothLocallyFinitePart (I := I) (coind i ρ)
  have hc : ∀ k Y w, π k (T Y w) = T (α k Y) (π k w) :=
    parabolicCompactActionOfEvaluation_covariant i ρ α D hA hα hD
  have ht := smoothLocallyFiniteDifferential_bilinear α π π hA hα hπ hπ T hc Z X f
  rw [ha] at ht
  have hcompact : T (b Z) = smoothLocallyFiniteDifferential hπ Z :=
    parabolicCompactActionOfEvaluation_compact i ρ α D hA hα hD b hb he Z
  rw [hcompact]
  exact eq_sub_iff_add_eq.mpr ht.symm

end CompactRealization

end Langlands.RealCoveringGroups
