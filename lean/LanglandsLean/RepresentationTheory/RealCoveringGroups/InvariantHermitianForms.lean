import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Invariant Hermitian forms for specified actions

A Hermitian form is the existing conjugate-first sesquilinear form with
`LinearMap.IsSymm`. The specified group and real Lie-algebra actions need not
come from a Harish-Chandra module. Smoothness and differential compatibility
are separate requirements.

## Knowledge base

The home node is `unitary_shimura.invariant_hermitian_forms` in
`RepresentationTheory.RealCoveringGroups`.

## Conversion glossary

`h.flip` interchanges the two arguments, so that Mathlib's `IsAdjointPair`,
which expects linearity in the first argument, applies to a conjugate-first
form. The original conjugate-first form remains `h`; `h.flip` is used only
in the comparison with Mathlib's adjoint predicates.
The real scalar action on `V` is the compatible restriction of complex scalars,
expressed by the standard `IsScalarTower ℝ ℂ V` hypothesis.
-/

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A Hermitian form is invariant under the specified group and real Lie-algebra
actions when both literal invariance equations hold.

Blueprint: unitary_shimura.invariant_hermitian_forms
-/
def IsInvariantHermitianForm (ρ : Representation ℂ K V)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  h.IsSymm ∧
    (∀ (k : K) (v w : V), h (ρ k v) (ρ k w) = h v w) ∧
    (∀ (X : L) (v w : V), h (σ X v) w + h v (σ X w) = 0)

/-- The specified actions are unitarizable if an existing positive definite
scalar-product structure satisfies the group and infinitesimal invariance
equations. No topology on the representation space is assumed.

Blueprint: unitary_shimura.invariant_hermitian_forms
-/
def IsUnitarizable (ρ : Representation ℂ K V)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) : Prop :=
  ∃ c : InnerProductSpace.Core ℂ V,
    (∀ (k : K) (v w : V), c.inner (ρ k v) (ρ k w) = c.inner v w) ∧
    (∀ (X : L) (v w : V), c.inner (σ X v) w + c.inner v (σ X w) = 0)

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Group invariance is equivalent to the existing adjoint-pair condition,
after reversing the arguments of a conjugate-first form.

Blueprint: unitary_shimura.invariant_hermitian_forms
-/
theorem group_invariant_iff_isAdjointPair (ρ : Representation ℂ K V)
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    (∀ (k : K) (v w : V), h (ρ k v) (ρ k w) = h v w) ↔
      ∀ k : K, LinearMap.IsAdjointPair h.flip h.flip (ρ k) (ρ k⁻¹) := by
  constructor
  · intro hh k v w
    have hi := hh k (ρ k⁻¹ w) v
    simpa using hi
  · intro hh k v w
    have hi := hh k w (ρ k v)
    simpa using hi

/-- Infinitesimal invariance is equivalent to the existing adjoint-pair
condition with the negative endomorphism.

Blueprint: unitary_shimura.invariant_hermitian_forms
-/
theorem infinitesimal_invariant_iff_isAdjointPair
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    (∀ (X : L) (v w : V), h (σ X v) w + h v (σ X w) = 0) ↔
      ∀ X : L, LinearMap.IsAdjointPair h.flip h.flip (σ X) (-(σ X)) := by
  constructor
  · intro hh X v w
    have hi := hh X w v
    change h w (σ X v) = h (-(σ X w)) v
    simp only [map_neg, LinearMap.neg_apply]
    exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hi)
  · intro hh X v w
    have hi := hh X w v
    change h v (σ X w) = h (-(σ X v)) w at hi
    simp only [map_neg, LinearMap.neg_apply] at hi
    rw [hi, add_neg_cancel]

/-- The literal invariant-Hermitian definition agrees with the two existing
adjoint-pair conditions.

Blueprint: unitary_shimura.invariant_hermitian_forms
-/
theorem isInvariantHermitianForm_iff (ρ : Representation ℂ K V)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    IsInvariantHermitianForm ρ σ h ↔ h.IsSymm ∧
      (∀ k : K, LinearMap.IsAdjointPair h.flip h.flip (ρ k) (ρ k⁻¹)) ∧
      (∀ X : L, LinearMap.IsAdjointPair h.flip h.flip (σ X) (-(σ X))) := by
  rw [IsInvariantHermitianForm, group_invariant_iff_isAdjointPair,
    infinitesimal_invariant_iff_isAdjointPair]

/-- Existence of an invariant scalar-product core is exactly existence of a
positive definite invariant conjugate-first sesquilinear form. This comparison
uses no chosen basis or topology.

Blueprint: unitary_shimura.invariant_hermitian_forms
-/
theorem isUnitarizable_iff (ρ : Representation ℂ K V)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) :
    IsUnitarizable ρ σ ↔
      ∃ h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
        IsInvariantHermitianForm ρ σ h ∧ ∀ v : V, v ≠ 0 → 0 < (h v v).re := by
  constructor
  · rintro ⟨c, hcK, hcL⟩
    let : InnerProductSpace.Core ℂ V := c
    let h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
      LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) c.inner
        c.add_left
        (fun z v w ↦ by simpa using c.smul_left v w z)
        (fun v w u ↦ InnerProductSpace.Core.inner_add_right v w u)
        (fun z v w ↦ by simpa using
          (InnerProductSpace.Core.inner_smul_right v w (r := z)))
    refine ⟨h, ⟨⟨fun v w ↦ c.conj_inner_symm w v⟩, hcK, hcL⟩, ?_⟩
    intro v hv
    apply lt_of_le_of_ne (c.re_inner_nonneg v)
    intro heq
    apply hv
    apply c.definite v
    apply Complex.ext
    · exact heq.symm
    · simpa using (InnerProductSpace.Core.inner_self_im (𝕜 := ℂ) v)
  · rintro ⟨h, ⟨hh, hK, hL⟩, hpos⟩
    let c : InnerProductSpace.Core ℂ V :=
      { inner := fun v w ↦ h v w
        conj_inner_symm := fun v w ↦ hh.eq w v
        re_inner_nonneg := fun v ↦ by
          by_cases hv : v = 0
          · simp [hv]
          · exact le_of_lt (hpos v hv)
        add_left := fun v w u ↦ by simp
        smul_left := fun v w z ↦ by simp
        definite := fun v hz ↦ by
          by_contra hv
          have hp := hpos v hv
          simp [hz] at hp }
    exact ⟨c, hK, hL⟩

end Langlands.RealCoveringGroups
