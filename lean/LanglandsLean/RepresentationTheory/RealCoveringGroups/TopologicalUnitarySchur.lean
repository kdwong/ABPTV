import LanglandsLean.RepresentationTheory.RealCoveringGroups.TopologicalSelfAdjointSchur
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic

/-!
# Continuous complex Schur on the original unitary Hilbert carrier

Unitarity identifies each original group operator's adjoint with its
actual inverse. Thus taking adjoints preserves the original commutation
equations. The existing real and imaginary parts are selfadjoint and
commute with the same action. Their original real scalar identities
recombine into the complex scalar identity on the original carrier.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ComplexStarModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint of an original unitary group operator is the operator
of the original inverse group element.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem unitary_contRepresentation_adjoint_eq_inverse
    {G E : Type*} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : ContRepresentation ℂ G E)
    (hρ : ∀ (g : G) (v w : E), inner ℂ (ρ g v) (ρ g w) = inner ℂ v w)
    (g : G) : (ρ g).adjoint = ρ g⁻¹ := by
  ext v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h := hρ g (ρ g⁻¹ v) w
  have hinv : ρ g (ρ g⁻¹ v) = v := by
    change ρ.toRepresentation g (ρ.toRepresentation g⁻¹ v) = v
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [hinv] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- Every bounded operator commuting with the original topologically
irreducible unitary Hilbert representation is a complex scalar identity.
This uses the literal closed-subspace condition and the original topology.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem unitary_commuting_operator_eq_complex_scalar
    {G E : Type*} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    (ρ : ContRepresentation ℂ G E)
    (hρ : ∀ (g : G) (v w : E), inner ℂ (ρ g v) (ρ g w) = inner ℂ v w)
    (hirr : ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
      (∀ (g : G) (v : E), v ∈ S → ρ g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (T : E →L[ℂ] E)
    (hcomm : ∀ (g : G) (v : E), T (ρ g v) = ρ g (T v)) :
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ E := by
  have hstarρ (g : G) : star (ρ g) = ρ g⁻¹ :=
    unitary_contRepresentation_adjoint_eq_inverse ρ hρ g
  have hstarcomm (g : G) (v : E) : star T (ρ g v) = ρ g (star T v) := by
    have h : T * ρ g⁻¹ = ρ g⁻¹ * T := ContinuousLinearMap.ext (hcomm g⁻¹)
    have h' := congrArg star h
    rw [star_mul, star_mul, hstarρ, inv_inv] at h'
    exact congrArg (fun D : E →L[ℂ] E ↦ D v) h'.symm
  have hrealcomm (g : G) (v : E) : (ℜ T : E →L[ℂ] E) (ρ g v) =
      ρ g ((ℜ T : E →L[ℂ] E) v) := by
    simp only [realPart_apply_coe, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, hcomm, hstarcomm, map_add, map_smul_of_tower]
  have himagcomm (g : G) (v : E) : (ℑ T : E →L[ℂ] E) (ρ g v) =
      ρ g ((ℑ T : E →L[ℂ] E) v) := by
    simp only [imaginaryPart_apply_coe, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, hcomm, hstarcomm, map_sub,
      map_smul, map_smul_of_tower]
  obtain ⟨a, ha⟩ := selfAdjoint_commuting_operator_eq_real_scalar
    ρ hirr (ℜ T : E →L[ℂ] E) (ℜ T).property hrealcomm
  obtain ⟨b, hb⟩ := selfAdjoint_commuting_operator_eq_real_scalar
    ρ hirr (ℑ T : E →L[ℂ] E) (ℑ T).property himagcomm
  refine ⟨(a : ℂ) + Complex.I * (b : ℂ), ?_⟩
  calc
    T = (ℜ T : E →L[ℂ] E) + Complex.I • (ℑ T : E →L[ℂ] E) :=
      (realPart_add_I_smul_imaginaryPart T).symm
    _ = ((a : ℂ) + Complex.I * (b : ℂ)) • ContinuousLinearMap.id ℂ E := by
      rw [ha, hb, smul_smul, add_smul]

end Langlands.RealCoveringGroups
