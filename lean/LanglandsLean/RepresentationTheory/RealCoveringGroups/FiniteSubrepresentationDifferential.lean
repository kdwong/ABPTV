import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationDifferential
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Smoothness and actual differentials of original finite subrepresentations

The original representations and orbit differentials occur in the
conclusions. Finite coordinate spaces and a linear left inverse are
used only to prove smoothness and the chain-rule identity.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {E H G V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- An original finite subrepresentation of a smooth finite
representation is smooth, through its actual injective intertwiner.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isSmoothFiniteRepresentation_of_injective_intertwining
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (j : W →ₗ[ℂ] V) (hj : Function.Injective j)
    (hinter : ∀ g w, j (τ g w) = ρ g (j w)) :
    IsSmoothFiniteRepresentation (I := I) hW τ := by
  let := hV
  let := hW
  let FV := Fin (Module.finrank ℂ V) → ℂ
  let FW := Fin (Module.finrank ℂ W) → ℂ
  let eV : V ≃ₗ[ℂ] FV := (Module.finBasis ℂ V).equivFun
  let eW : W ≃ₗ[ℂ] FW := (Module.finBasis ℂ W).equivFun
  let J : FW →ₗ[ℂ] FV := eV.toLinearMap.comp (j.comp eW.symm.toLinearMap)
  have hJ : Function.Injective J := eV.injective.comp (hj.comp eW.symm.injective)
  obtain ⟨P, hP⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hJ)
  let PC : FV →L[ℝ] FW := (P.restrictScalars ℝ).toContinuousLinearMap
  have hs := (isSmoothFiniteRepresentation_iff_contMDiff hV ρ eV).mp hρ
  apply (isSmoothFiniteRepresentation_iff_contMDiff hW τ eW).mpr
  intro w
  have heq : (fun g : G ↦ eW (τ g w)) =
      fun g : G ↦ PC (eV (ρ g (j w))) := by
    funext g
    have h := congrArg (fun Q : FW →ₗ[ℂ] FW ↦ Q (eW (τ g w))) hP
    change P (eV (j (eW.symm (eW (τ g w))))) = eW (τ g w) at h
    rw [eW.symm_apply_apply, hinter] at h
    exact h.symm
  rw [heq]
  exact PC.contMDiff.comp (hs (j w))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Every original complex-linear intertwiner identifies the actual
finite-dimensional orbit differentials, without an injectivity premise.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finiteRepresentationDifferential_natural_of_intertwining
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ)
    (j : W →ₗ[ℂ] V) (hinter : ∀ g w, j (τ g w) = ρ g (j w))
    (X : GroupLieAlgebra I G) (w : W) :
    j (finiteRepresentationDifferential hW τ hτ X w) =
      finiteRepresentationDifferential hV ρ hρ X (j w) := by
  let := hV
  let := hW
  let FV := Fin (Module.finrank ℂ V) → ℂ
  let FW := Fin (Module.finrank ℂ W) → ℂ
  let eV : V ≃ₗ[ℂ] FV := (Module.finBasis ℂ V).equivFun
  let eW : W ≃ₗ[ℂ] FW := (Module.finBasis ℂ W).equivFun
  let J : FW →L[ℝ] FV :=
    ((eV.toLinearMap.comp (j.comp eW.symm.toLinearMap)).restrictScalars ℝ).toContinuousLinearMap
  have hJvalue (v : W) : J (eW v) = eV (j v) := by
    change eV (j (eW.symm (eW v))) = eV (j v)
    rw [eW.symm_apply_apply]
  have hWorbit := (isSmoothFiniteRepresentation_iff_contMDiff hW τ eW).mp hτ w
  have heq : J ∘ (fun g : G ↦ eW (τ g w)) = fun g : G ↦ eV (ρ g (j w)) := by
    funext g
    change eV (j (eW.symm (eW (τ g w)))) = eV (ρ g (j w))
    rw [eW.symm_apply_apply, hinter]
  apply eV.injective
  rw [← hJvalue]
  rw [finiteRepresentationDifferential_apply, finiteRepresentationDifferential_apply,
    finiteOrbitDerivative_map hW τ eW hτ,
    finiteOrbitDerivative_map hV ρ eV hρ]
  have hchain := mfderiv_comp (1 : G)
    J.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (hWorbit.mdifferentiableAt (x := (1 : G)) (by simp))
  have hJ : mfderiv 𝓘(ℝ, FW) 𝓘(ℝ, FV) J (eW (τ 1 w)) = J :=
    J.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [heq, hJ] at hchain
  exact (congrArg (fun L : GroupLieAlgebra I G →L[ℝ] FV ↦ L X) hchain).symm

set_option backward.isDefEq.respectTransparency false in
/-- Complexifying the actual differentials preserves the intertwining
identity for a finite-dimensional group intertwiner.

Blueprint: unitary_shimura.complexified_finite_intertwiner_naturality
-/
theorem complexifiedFiniteRepresentationDifferential_natural_of_intertwining
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ)
    (j : W →ₗ[ℂ] V) (hinter : ∀ g w, j (τ g w) = ρ g (j w))
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (w : W) :
    j (complexifiedFiniteRepresentationDifferential hW τ hτ X w) =
      complexifiedFiniteRepresentationDifferential hV ρ hρ X (j w) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul c Y =>
      simp only [complexifiedFiniteRepresentationDifferential_tmul, LinearMap.smul_apply, map_smul,
        finiteRepresentationDifferential_natural_of_intertwining hV hW ρ τ hρ hτ j hinter]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end Langlands.RealCoveringGroups
