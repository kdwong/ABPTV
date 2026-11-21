import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationDifferential
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Differentiation of the diagonal action on a finite tensor product

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open Module
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance tensorDifferentialModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance tensorDifferentialScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- The orbit differential of the diagonal action on a pure tensor is the
sum of the orbit differentials in the two factors.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem finiteRepresentationDifferential_tprod_tmul
    (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W) (hT : Module.Finite ℂ (V ⊗[ℂ] W))
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ)
    (hστ : IsSmoothFiniteRepresentation (I := I) hT (ρ.tprod τ))
    (Z : GroupLieAlgebra I K) (v : V) (w : W) :
    finiteRepresentationDifferential hT (ρ.tprod τ) hστ Z (v ⊗ₜ[ℂ] w) =
      (finiteRepresentationDifferential hV ρ hρ Z v ⊗ₜ[ℂ] w) +
        (v ⊗ₜ[ℂ] finiteRepresentationDifferential hW τ hτ Z w) := by
  let := hV
  let := hW
  let := hT
  let F := Fin (Module.finrank ℂ V) → ℂ
  let G := Fin (Module.finrank ℂ W) → ℂ
  let T := Fin (Module.finrank ℂ (V ⊗[ℂ] W)) → ℂ
  let eV : V ≃ₗ[ℂ] F := (Module.finBasis ℂ V).equivFun
  let eW : W ≃ₗ[ℂ] G := (Module.finBasis ℂ W).equivFun
  let eT : (V ⊗[ℂ] W) ≃ₗ[ℂ] T := (Module.finBasis ℂ (V ⊗[ℂ] W)).equivFun
  let L : F →ₗ[ℝ] G →ₗ[ℝ] T := LinearMap.mk₂ ℝ
    (fun x y ↦ eT (eV.symm x ⊗ₜ[ℂ] eW.symm y))
    (by intros; simp [TensorProduct.add_tmul])
    (fun a x y ↦ (((eT.toLinearMap.comp ((TensorProduct.mk ℂ V W).flip (eW.symm y))).comp
      eV.symm.toLinearMap).restrictScalars ℝ).map_smul a x)
    (by intros; simp [TensorProduct.tmul_add])
    (fun a x y ↦ (((eT.toLinearMap.comp (TensorProduct.mk ℂ V W (eV.symm x))).comp
      eW.symm.toLinearMap).restrictScalars ℝ).map_smul a y)
  let B := L.toContinuousBilinearMap
  let f : K → F := fun k ↦ eV (ρ k v)
  let g : K → G := fun k ↦ eW (τ k w)
  have hf : MDifferentiableAt I 𝓘(ℝ, F) f (1 : K) :=
    ((isSmoothFiniteRepresentation_iff_contMDiff hV ρ eV).mp hρ v).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I 𝓘(ℝ, G) g (1 : K) :=
    ((isSmoothFiniteRepresentation_iff_contMDiff hW τ eW).mp hτ w).mdifferentiableAt (by simp)
  have hpair : HasMFDerivAt I 𝓘(ℝ, F × G) (fun k ↦ (f k, g k)) (1 : K)
      ((mfderiv I 𝓘(ℝ, F) f 1).prod (mfderiv I 𝓘(ℝ, G) g 1)) :=
    ⟨hf.continuousAt.prodMk hg.continuousAt, hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  have hB := (B.isBoundedBilinearMap.hasFDerivAt (f 1, g 1)).hasMFDerivAt
  have hd := (hB.comp (1 : K) hpair).mfderiv
  have ho : (fun k : K ↦ eT ((ρ.tprod τ) k (v ⊗ₜ[ℂ] w))) =
      (fun p : F × G ↦ B p.1 p.2) ∘ (fun k ↦ (f k, g k)) := by
    funext k
    simp [B, L, f, g, Representation.tprod_apply, TensorProduct.map_tmul]
  have hV' := finiteOrbitDerivative_map hV ρ eV hρ v Z
  have hW' := finiteOrbitDerivative_map hW τ eW hτ w Z
  apply eT.injective
  simp only [finiteRepresentationDifferential_apply, map_add]
  rw [finiteOrbitDerivative_map hT (ρ.tprod τ) eT hστ, ho, hd]
  change B (f 1) (mfderiv I 𝓘(ℝ, G) g 1 Z) + B (mfderiv I 𝓘(ℝ, F) f 1 Z) (g 1) = _
  rw [← hV', ← hW']
  simp [B, L, f, g, add_comm]

end Langlands.RealCoveringGroups
