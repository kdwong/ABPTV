import LanglandsLean.RepresentationTheory.RealCoveringGroups.TopologicalUnitarySchur
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-!
# Continuous intertwiners between original irreducible unitary actions

The original Hilbert adjoint intertwines in the reverse direction.
The two positive compositions are scalar identities by continuous Schur.
Their common nonzero scalar gives an explicit bounded inverse. Every
other original continuous intertwiner is a scalar multiple of this one,
so the existing space of continuous intertwining maps is finite dimensional.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

section Hilbert

variable {G E F : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
  (π : ContRepresentation ℂ G E) (σ : ContRepresentation ℂ G F)
  (hπ : ∀ (g : G) (v w : E), inner ℂ (π g v) (π g w) = inner ℂ v w)
  (hσ : ∀ (g : G) (v w : F), inner ℂ (σ g v) (σ g w) = inner ℂ v w)

set_option backward.isDefEq.respectTransparency false in
/-- The original adjoint of a continuous intertwiner between unitary
actions is equivariant in the reverse direction on the same Hilbert spaces.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem continuous_unitary_intertwiner_adjoint_equivariant
    (S : E →L[ℂ] F) (hS : ∀ (g : G) (v : E), S (π g v) = σ g (S v)) :
    ∀ (g : G) (w : F), S.adjoint (σ g w) = π g (S.adjoint w) := by
  intro g w
  have h : S.comp (π g⁻¹) = (σ g⁻¹).comp S := ContinuousLinearMap.ext (hS g⁻¹)
  have h' := congrArg (fun T : E →L[ℂ] F ↦ T.adjoint) h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    unitary_contRepresentation_adjoint_eq_inverse π hπ,
    unitary_contRepresentation_adjoint_eq_inverse σ hσ, inv_inv] at h'
  exact congrArg (fun T : F →L[ℂ] E ↦ T w) h'.symm

variable
  (hirrπ : ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
    (∀ (g : G) (v : E), v ∈ S → π g v ∈ S) → S = ⊥ ∨ S = ⊤)
  (hirrσ : ∀ S : Submodule ℂ F, IsClosed (S : Set F) →
    (∀ (g : G) (v : F), v ∈ S → σ g v ∈ S) → S = ⊥ ∨ S = ⊤)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Every nonzero original continuous intertwiner between topologically
irreducible unitary Hilbert actions has a continuous inverse.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem continuous_unitary_intertwiner_equiv
    (S : E →L[ℂ] F) (hS : ∀ (g : G) (v : E), S (π g v) = σ g (S v)) (hne : S ≠ 0) :
    ∃ e : E ≃L[ℂ] F, e.toContinuousLinearMap = S := by
  classical
  have hSad := continuous_unitary_intertwiner_adjoint_equivariant π σ hπ hσ S hS
  have hAcomm (g : G) (v : E) : S.adjoint (S (π g v)) =
      π g (S.adjoint (S v)) := by rw [hS, hSad]
  have hBcomm (g : G) (v : F) : S (S.adjoint (σ g v)) =
      σ g (S (S.adjoint v)) := by rw [hSad, hS]
  obtain ⟨a, hA⟩ := unitary_commuting_operator_eq_complex_scalar
    π hπ hirrπ (S.adjoint.comp S) hAcomm
  obtain ⟨b, hB⟩ := unitary_commuting_operator_eq_complex_scalar
    σ hσ hirrσ (S.comp S.adjoint) hBcomm
  have hApoint (v : E) : S.adjoint (S v) = a • v :=
    congrArg (fun T : E →L[ℂ] E ↦ T v) hA
  have hBpoint (w : F) : S (S.adjoint w) = b • w :=
    congrArg (fun T : F →L[ℂ] F ↦ T w) hB
  have ha : a ≠ 0 := by
    intro hz
    apply hne
    ext v
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have h := S.adjoint_inner_left v (S v)
    rw [hApoint, hz, zero_smul, inner_zero_left] at h
    exact h.symm
  obtain ⟨v, hv⟩ : ∃ v : E, S v ≠ 0 := by
    by_contra! h
    apply hne
    ext v
    exact h v
  have hab : a = b := by
    apply smul_left_injective ℂ hv
    calc
      a • S v = S (a • v) := (S.map_smul a v).symm
      _ = S (S.adjoint (S v)) := by rw [hApoint]
      _ = b • S v := hBpoint (S v)
  let R : F →L[ℂ] E := a⁻¹ • S.adjoint
  have hRS (v : E) : R (S v) = v := by
    change a⁻¹ • S.adjoint (S v) = v
    rw [hApoint, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hSR (w : F) : S (R w) = w := by
    change S (a⁻¹ • S.adjoint w) = w
    rw [map_smul, hBpoint, ← hab, smul_smul, inv_mul_cancel₀ ha, one_smul]
  let e : E ≃L[ℂ] F := {
    toLinearEquiv := {
      toFun := S
      invFun := R
      left_inv := hRS
      right_inv := hSR
      map_add' := S.map_add
      map_smul' := S.map_smul }
    continuous_toFun := S.continuous
    continuous_invFun := R.continuous }
  exact ⟨e, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every original continuous intertwiner is a complex scalar multiple
of any prescribed nonzero original continuous intertwiner.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem continuous_unitary_intertwiner_scalar_multiple
    (S T : E →L[ℂ] F)
    (hS : ∀ (g : G) (v : E), S (π g v) = σ g (S v))
    (hT : ∀ (g : G) (v : E), T (π g v) = σ g (T v)) (hne : S ≠ 0) :
    ∃ c : ℂ, T = c • S := by
  obtain ⟨e, he⟩ := continuous_unitary_intertwiner_equiv π σ hπ hσ hirrπ hirrσ S hS hne
  have hepoint (v : E) : e v = S v := congrArg (fun D : E →L[ℂ] F ↦ D v) he
  have hinv (g : G) (w : F) : e.symm (σ g w) = π g (e.symm w) := by
    apply e.injective
    rw [e.apply_symm_apply, hepoint, hS, ← hepoint, e.apply_symm_apply]
  let R := e.symm.toContinuousLinearMap.comp T
  have hRcomm (g : G) (v : E) : R (π g v) = π g (R v) := by
    change e.symm (T (π g v)) = π g (e.symm (T v))
    rw [hT, hinv]
  obtain ⟨c, hc⟩ := unitary_commuting_operator_eq_complex_scalar π hπ hirrπ R hRcomm
  refine ⟨c, ?_⟩
  ext v
  have hv : e.symm (T v) = c • v := congrArg (fun D : E →L[ℂ] E ↦ D v) hc
  have h := congrArg e hv
  rw [e.apply_symm_apply, map_smul, hepoint] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The existing complex vector space of continuous intertwining maps
between original topologically irreducible unitary actions is finite.
The original Hilbert spaces may both be infinite dimensional.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem module_finite_continuous_unitary_intertwiners :
    Module.Finite ℂ (ContIntertwiningMap π σ) := by
  classical
  let M := ContIntertwiningMap π σ
  by_cases hz : ∀ T : M, T = 0
  · apply Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] M)
    intro T
    exact ⟨0, (hz T).symm⟩
  · push_neg at hz
    obtain ⟨S, hS⟩ := hz
    have hSmap : S.toContinuousLinearMap ≠ 0 := by
      intro hzero
      exact hS (ContIntertwiningMap.ext hzero)
    let f : ℂ →ₗ[ℂ] M := LinearMap.toSpanSingleton ℂ M S
    apply Module.Finite.of_surjective f
    intro T
    obtain ⟨c, hc⟩ := continuous_unitary_intertwiner_scalar_multiple
      π σ hπ hσ hirrπ hirrσ S.toContinuousLinearMap T.toContinuousLinearMap
      (fun g v ↦ S.isIntertwining g v) (fun g v ↦ T.isIntertwining g v) hSmap
    refine ⟨c, ?_⟩
    apply ContIntertwiningMap.ext
    simpa only [f, LinearMap.toSpanSingleton_apply, ContIntertwiningMap.toContinuousLinearMap_smul]
      using hc.symm

end Hilbert

end Langlands.RealCoveringGroups
