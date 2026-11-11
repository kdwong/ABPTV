import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalJointActionFreeAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactInvariantFunctional

/-!
# Original coefficients from a nonzero spherical intertwiner

The original compact and Lie generator identities extend to the actual
common free algebra. A map nonzero on the original spherical line then
identifies normalized coefficients by uniqueness of the original compact
functional. The intertwiner is not required to be invertible.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (π : Representation ℂ K W) (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W)

set_option backward.isDefEq.respectTransparency false in
/-- Intertwining the original compact and Lie generators intertwines
every element of the actual common free algebra on the original carriers.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem freeAlgebra_intertwining_of_original_generators
    (T : ρ.IntertwiningMap π)
    (hLie : ∀ (X : g) (x : V), T (σ X x) = τ X (T x)) :
    let q₁ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
    let q₂ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom π τ) (jointActionLieHom π τ))
    ∀ (r : FreeAlgebra ℂ (K ⊕ g)) (x : V), T (q₁ r • x) = q₂ r • T x := by
  dsimp only
  let q₁ := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
  let q₂ := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom π τ) (jointActionLieHom π τ))
  obtain ⟨_, hq₁K, hq₁L⟩ := freeAlgebra_original_jointAction_surjective ρ σ
  obtain ⟨_, hq₂K, hq₂L⟩ := freeAlgebra_original_jointAction_surjective π τ
  intro r
  induction r using FreeAlgebra.induction with
  | grade0 c =>
      intro x
      rw [AlgHom.commutes, AlgHom.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | grade1 i =>
      intro x
      cases i with
      | inl k =>
          rw [hq₁K, hq₂K]
          exact T.isIntertwining ρ π k x
      | inr X =>
          rw [hq₁L, hq₂L]
          exact hLie X x
  | mul a b ha hb =>
      intro x
      rw [map_mul, map_mul, mul_smul, mul_smul, ha, hb]
  | add a b ha hb =>
      intro x
      rw [map_add, map_add, add_smul, add_smul, map_add, ha, hb]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- A compact and Lie intertwiner nonzero on the original spherical
line identifies every original normalized ambient coefficient. No
invertibility hypothesis is imposed at the integral parameters.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem spherical_coefficients_eq_of_nonzero_spherical_intertwiner
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [ChartedSpace H K] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (hdim : Module.finrank ℂ ρ.invariants = 1)
    (v : ρ.invariants) (w : π.invariants) (hv : v ≠ 0)
    (lV : V →ₗ[ℂ] ℂ) (lW : W →ₗ[ℂ] ℂ)
    (hlV : lV (v : V) = 1) (hlW : lW (w : W) = 1)
    (hKV : ∀ (k : K) (x : V), lV (ρ k x) = lV x)
    (hKW : ∀ (k : K) (x : W), lW (π k x) = lW x)
    (T : ρ.IntertwiningMap π)
    (hLie : ∀ (X : g) (x : V), T (σ X x) = τ X (T x))
    (c : ℂ) (hc : c ≠ 0) (hTv : T (v : V) = c • (w : W)) :
    let q₁ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
    let q₂ := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom π τ) (jointActionLieHom π τ))
    ∀ r : FreeAlgebra ℂ (K ⊕ g), lV (q₁ r • (v : V)) = lW (q₂ r • (w : W)) := by
  dsimp only
  let q₁ := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom ρ σ) (jointActionLieHom ρ σ))
  let q₂ := FreeAlgebra.lift ℂ
    (Sum.elim (jointActionCompactHom π τ) (jointActionLieHom π τ))
  obtain ⟨l, hl, huniq⟩ := existsUnique_normalized_compactInvariant_functional ρ hρ hdim v hv
  let a := c⁻¹ • (lW.comp T.toLinearMap)
  have ha : a (v : V) = 1 ∧ ∀ (k : K) (x : V), a (ρ k x) = a x := by
    constructor
    · change c⁻¹ • lW (T (v : V)) = 1
      rw [hTv, map_smul, hlW]
      simp only [smul_eq_mul, mul_one, inv_mul_cancel₀ hc]
    · intro k x
      change c⁻¹ • lW (T (ρ k x)) = c⁻¹ • lW (T x)
      rw [T.isIntertwining ρ π k x, hKW]
  have hnorm : a = lV := (huniq a ha).trans (huniq lV ⟨hlV, hKV⟩).symm
  have hnormApply (x : V) : c⁻¹ * lW (T x) = lV x :=
    congrArg (fun f : V →ₗ[ℂ] ℂ ↦ f x) hnorm
  have hintertwine := freeAlgebra_intertwining_of_original_generators ρ σ π τ T hLie
  intro r
  calc
    lV (q₁ r • (v : V)) = c⁻¹ * lW (T (q₁ r • (v : V))) :=
      (hnormApply _).symm
    _ = c⁻¹ * lW (q₂ r • T (v : V)) := by rw [hintertwine]
    _ = lW (q₂ r • (w : W)) := by
      rw [hTv, smul_comm (q₂ r) c, map_smul, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end Langlands.RealCoveringGroups
