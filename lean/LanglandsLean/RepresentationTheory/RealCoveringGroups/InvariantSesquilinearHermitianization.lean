import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms

/-! # Invariant Hermitian forms from invariant sesquilinear pairings -/

noncomputable section

open scoped ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero invariant sesquilinear form yields a nonzero invariant
Hermitian form on the same representation.

Blueprint: unitary_shimura.distinguished_paired_quotients
-/
theorem exists_nonzero_invariantHermitianForm_of_sesquilinear
    (ρ : Representation ℂ K V) (d : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b ≠ 0)
    (hK : ∀ k v w, b (ρ k v) (ρ k w) = b v w)
    (hL : ∀ X v w, b (d X v) w + b v (d X w) = 0) :
    ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, H ≠ 0 ∧ IsInvariantHermitianForm ρ d H := by
  let b' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w ↦ conj (b w v))
      (fun _ _ _ ↦ by simp)
      (fun c v w ↦ by
        change conj (b w (c • v)) = conj c * conj (b w v)
        rw [map_smul, smul_eq_mul, map_mul])
      (fun _ _ _ ↦ by simp)
      (fun c v w ↦ by
        change conj (b (c • w) v) = c * conj (b w v)
        rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj])
  have hK' (k : K) (v w : V) : b' (ρ k v) (ρ k w) = b' v w :=
    congrArg (starRingEnd ℂ) (hK k w v)
  have hL' (X : L) (v w : V) : b' (d X v) w + b' v (d X w) = 0 := by
    change conj (b w (d X v)) + conj (b (d X w) v) = 0
    simpa only [map_add, map_zero, add_comm] using congrArg (starRingEnd ℂ) (hL X w v)
  by_cases hz : b + b' = 0
  · have hneg (v w : V) : conj (b w v) = -b v w := by
      apply eq_neg_iff_add_eq_zero.mpr
      have h := DFunLike.congr_fun (DFunLike.congr_fun hz v) w
      change b v w + conj (b w v) = 0 at h
      rwa [add_comm]
    refine ⟨Complex.I • b, smul_ne_zero Complex.I_ne_zero hb, ⟨⟨?_⟩, ?_, ?_⟩⟩
    · intro v w
      change conj (Complex.I * b v w) = Complex.I * b w v
      rw [map_mul, Complex.conj_I, hneg w v, neg_mul_neg]
    · intro k v w
      change Complex.I * b (ρ k v) (ρ k w) = Complex.I * b v w
      rw [hK]
    · intro X v w
      change Complex.I * b (d X v) w + Complex.I * b v (d X w) = 0
      rw [← mul_add, hL, mul_zero]
  · refine ⟨b + b', hz, ⟨⟨?_⟩, ?_, ?_⟩⟩
    · intro v w
      change conj (b v w + conj (b w v)) = b w v + conj (b v w)
      rw [map_add, Complex.conj_conj, add_comm]
    · intro k v w
      change b (ρ k v) (ρ k w) + b' (ρ k v) (ρ k w) = b v w + b' v w
      rw [hK, hK']
    · intro X v w
      change (b (d X v) w + b' (d X v) w) + (b v (d X w) + b' v (d X w)) = 0
      rw [add_add_add_comm, hL, hL', zero_add]

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero invariant pairing with an equivalent representation
gives a nonzero invariant Hermitian form.

Blueprint: unitary_shimura.distinguished_paired_quotients
-/
theorem exists_nonzero_invariantHermitianForm_of_invariant_pairing_equiv
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (ρ : Representation ℂ K V) (ρ' : Representation ℂ K W)
    (d : L →ₗ⁅ℝ⁆ Module.End ℂ V) (d' : L →ₗ⁅ℝ⁆ Module.End ℂ W)
    (b : V →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hb : b ≠ 0)
    (hK : ∀ k v w, b (ρ k v) (ρ' k w) = b v w)
    (hL : ∀ X v w, b (d X v) w + b v (d' X w) = 0)
    (e : V ≃ₗ[ℂ] W)
    (heK : ∀ k v, e (ρ k v) = ρ' k (e v))
    (heL : ∀ X v, e (d X v) = d' X (e v)) :
    ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, H ≠ 0 ∧ IsInvariantHermitianForm ρ d H := by
  let B := b.compl₂ e.toLinearMap
  have hB : B ≠ 0 := by
    intro hz
    apply hb
    apply DFunLike.ext
    intro v
    apply DFunLike.ext
    intro w
    obtain ⟨x, rfl⟩ := e.surjective w
    change B v x = 0
    rw [hz, LinearMap.zero_apply, LinearMap.zero_apply]
  refine exists_nonzero_invariantHermitianForm_of_sesquilinear ρ d B hB ?_ ?_
  · intro k v w
    change b (ρ k v) (e (ρ k w)) = b v (e w)
    rw [heK, hK]
  · intro X v w
    change b (d X v) (e w) + b v (e (d X w)) = 0
    rw [heL, hL]

end Langlands.RealCoveringGroups
