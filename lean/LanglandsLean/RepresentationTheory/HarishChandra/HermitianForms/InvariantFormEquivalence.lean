import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantHermitianForms
import Mathlib.RepresentationTheory.Intertwining

/-! # Invariant positive definite forms under equivalence of the actions -/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  {ρ : Representation ℂ K V} {π : Representation ℂ K W}
  {σ : L →ₗ⁅ℝ⁆ Module.End ℂ V} {τ : L →ₗ⁅ℝ⁆ Module.End ℂ W}

private theorem isUnitarizable_of_intertwining_equiv
    (e : Representation.Equiv ρ π) (hLie : ∀ X v, e (σ X v) = τ X (e v))
    (h : IsUnitarizable π τ) : IsUnitarizable ρ σ := by
  obtain ⟨b, ⟨hs, hK, hL⟩, hp⟩ := (isUnitarizable_iff π τ).mp h
  let form : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w ↦ b (e v) (e w))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  apply (isUnitarizable_iff ρ σ).mpr
  refine ⟨form, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun v w ↦ hs.eq (e v) (e w)⟩
  · intro k v w
    change b (e (ρ k v)) (e (ρ k w)) = b (e v) (e w)
    have he (u : V) : e (ρ k u) = π k (e u) :=
      e.toIntertwiningMap.isIntertwining ρ π k u
    rw [he, he]
    exact hK k _ _
  · intro X v w
    change b (e (σ X v)) (e w) + b (e v) (e (σ X w)) = 0
    rw [hLie, hLie]
    exact hL X _ _
  · intro v hv
    exact hp (e v) (fun he ↦ hv (e.injective (he.trans e.map_zero.symm)))

/-- A linear equivalence intertwining the group and real Lie algebra actions
preserves and reflects the existence of a positive definite invariant
Hermitian form.

Blueprint: unitary_shimura.invariant_hermitian_forms
-/
theorem isUnitarizable_iff_of_intertwining_equiv
    (e : Representation.Equiv ρ π) (hLie : ∀ X v, e (σ X v) = τ X (e v)) :
    IsUnitarizable ρ σ ↔ IsUnitarizable π τ := by
  refine ⟨?_, isUnitarizable_of_intertwining_equiv e hLie⟩
  apply isUnitarizable_of_intertwining_equiv e.symm
  intro X w
  apply e.injective
  change e (e.symm (τ X w)) = e (σ X (e.symm w))
  rw [e.apply_symm_apply, hLie, e.apply_symm_apply]

/-- Surjective precomposition of the real Lie algebra action preserves and
reflects unitarizability through the same literal infinitesimal invariance
equations and the same positive definite form.

Blueprint: unitary_shimura.invariant_hermitian_forms
-/
theorem isUnitarizable_comp_lieHom_iff_of_surjective
    {L' : Type*} [LieRing L'] [LieAlgebra ℝ L']
    (f : L' →ₗ⁅ℝ⁆ L) (hf : Function.Surjective f)
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) :
    IsUnitarizable ρ (σ.comp f) ↔ IsUnitarizable ρ σ := by
  constructor
  · rintro ⟨b, hbK, hbL⟩
    refine ⟨b, hbK, fun X v w ↦ ?_⟩
    obtain ⟨X', rfl⟩ := hf X
    exact hbL X' v w
  · rintro ⟨b, hbK, hbL⟩
    exact ⟨b, hbK, fun X v w ↦ hbL (f X) v w⟩

end Langlands.RealCoveringGroups
