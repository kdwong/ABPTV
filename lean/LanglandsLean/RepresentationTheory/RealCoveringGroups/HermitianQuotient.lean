import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Positive semidefinite Hermitian forms on the radical quotient

Home node: `unitary_shimura.hermitian_quotient`.
The radical is the existing kernel of the original conjugate-first sesquilinear form.
The radical-quotient results assume no finite-dimensionality, topology, completeness, or
nondegeneracy. The final operator comparison uses the given normed inner-product space.
-/

noncomputable section
namespace Langlands.RealCoveringGroups

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The literal radical condition is membership in the existing form kernel. -/
theorem mem_hermitian_radical_iff (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v : V) :
    v ∈ h.ker ↔ ∀ w, h v w = 0 := by
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]

/-- A positive semidefinite Hermitian form vanishes on the diagonal exactly on its radical.

Blueprint: unitary_shimura.hermitian_quotient
-/
theorem mem_hermitian_radical_iff_self_eq_zero
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hh : h.IsSymm)
    (hpos : ∀ v, 0 ≤ (h v v).re) (v : V) :
    v ∈ h.ker ↔ h v v = 0 := by
  constructor
  · intro hv
    exact (mem_hermitian_radical_iff h v).mp hv v
  · intro hv
    let c : PreInnerProductSpace.Core ℂ V :=
      { inner := fun v w ↦ h v w
        conj_inner_symm := fun v w ↦ hh.eq w v
        re_inner_nonneg := hpos
        add_left := fun v w u ↦ by simp
        smul_left := fun v w z ↦ by simp }
    let : PreInnerProductSpace.Core ℂ V := c
    apply (mem_hermitian_radical_iff h v).mpr
    intro w
    have hcs := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) v w
    change ‖h v w‖ * ‖h w v‖ ≤ (h v v).re * (h w w).re at hcs
    have hnorm : ‖h w v‖ = ‖h v w‖ := by
      rw [← hh.eq v w]
      exact RCLike.norm_conj _
    rw [hnorm, hv] at hcs
    simp only [Complex.zero_re, zero_mul] at hcs
    exact norm_eq_zero.mp (mul_self_eq_zero.mp (le_antisymm hcs (mul_self_nonneg _)))

/-- The original form descends to a positive definite Hermitian form on its actual radical quotient.

Blueprint: unitary_shimura.hermitian_quotient
-/
theorem exists_positive_definite_hermitian_radical_quotient
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hh : h.IsSymm)
    (hpos : ∀ v, 0 ≤ (h v v).re) :
    ∃ q : (V ⧸ h.ker) →ₗ⋆[ℂ] (V ⧸ h.ker) →ₗ[ℂ] ℂ,
      (∀ v w, q (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = h v w) ∧
      q.IsSymm ∧
      (∀ x, 0 ≤ (q x x).re) ∧
      (∀ x, q x x = 0 ↔ x = 0) := by
  let q := LinearMap.IsRefl.liftQ₂ h h.ker hh.isRefl le_rfl
  refine ⟨q, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · constructor
    intro x y
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      induction y using Submodule.Quotient.induction_on with
      | H w => exact hh.eq v w
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | H v => exact hpos v
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      change h v v = 0 ↔ Submodule.Quotient.mk v = (0 : V ⧸ h.ker)
      rw [Submodule.Quotient.mk_eq_zero]
      exact (mem_hermitian_radical_iff_self_eq_zero h hh hpos v).symm



/-- For the actual form defined by a symmetric operator, the radical is its kernel.
The finite-dimensional self-adjoint case in the blueprint is a special case.

Blueprint: unitary_shimura.hermitian_quotient
-/
theorem ker_inner_compl₂_eq_ker_of_isSymmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) :
    ((innerₛₗ ℂ).compl₂ T).ker = T.ker := by
  ext v
  rw [mem_hermitian_radical_iff, LinearMap.mem_ker]
  constructor
  · intro hv
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hz := hv (T v)
    change inner ℂ v (T (T v)) = 0 at hz
    exact (hT v (T v)).trans hz
  · intro hv w
    change inner ℂ v (T w) = 0
    rw [← hT v w, hv, inner_zero_left]

section Invariance

attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Group invariance preserves the literal radical. -/
theorem hermitian_radical_group_stable
    (ρ : Representation ℂ K V) (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hK : ∀ (k : K) (v w : V), h (ρ k v) (ρ k w) = h v w) (k : K) :
    h.ker ≤ h.ker.comap (ρ k) := by
  intro v hv
  apply (mem_hermitian_radical_iff h (ρ k v)).mpr
  intro w
  have hi := hK k v (ρ k⁻¹ w)
  have hz := (mem_hermitian_radical_iff h v).mp hv (ρ k⁻¹ w)
  simpa using hi.trans hz

/-- Infinitesimal invariance preserves the literal radical. -/
theorem hermitian_radical_lie_stable
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hL : ∀ (X : L) (v w : V), h (σ X v) w + h v (σ X w) = 0) (X : L) :
    h.ker ≤ h.ker.comap (σ X) := by
  intro v hv
  apply (mem_hermitian_radical_iff h (σ X v)).mpr
  intro w
  have hi := hL X v w
  have hz := (mem_hermitian_radical_iff h v).mp hv (σ X w)
  simpa only [hz, add_zero] using hi

/-- An invariant positive semidefinite Hermitian form descends, with both original actions,
to a positive definite invariant form on the actual radical quotient.

Blueprint: unitary_shimura.hermitian_quotient
-/
theorem exists_invariant_positive_definite_hermitian_radical_quotient
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hinv : IsInvariantHermitianForm ρ σ h)
    (hpos : ∀ v, 0 ≤ (h v v).re) :
    ∃ (ρq : Representation ℂ K (V ⧸ h.ker))
      (σq : L →ₗ⁅ℝ⁆ Module.End ℂ (V ⧸ h.ker))
      (q : (V ⧸ h.ker) →ₗ⋆[ℂ] (V ⧸ h.ker) →ₗ[ℂ] ℂ),
      (∀ k v, ρq k (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ k v)) ∧
      (∀ X v, σq X (Submodule.Quotient.mk v) = Submodule.Quotient.mk (σ X v)) ∧
      (∀ v w, q (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = h v w) ∧
      IsInvariantHermitianForm ρq σq q ∧
      (∀ x, 0 ≤ (q x x).re) ∧ (∀ x, q x x = 0 ↔ x = 0) := by
  obtain ⟨hh, hK, hL⟩ := hinv
  obtain ⟨q, hq, hqs, hqpos, hqdef⟩ :=
    exists_positive_definite_hermitian_radical_quotient h hh hpos
  let stableK := hermitian_radical_group_stable ρ h hK
  let stableL := hermitian_radical_lie_stable σ h hL
  let ρq := ρ.quotient h.ker stableK
  let σq : L →ₗ⁅ℝ⁆ Module.End ℂ (V ⧸ h.ker) :=
    { toFun := fun X ↦ h.ker.mapQ h.ker (σ X) (stableL X)
      map_add' := by
        intro X Y
        apply LinearMap.ext
        intro x
        induction x using Submodule.Quotient.induction_on with
        | H v =>
          simp only [map_add, LinearMap.add_apply, Submodule.mapQ_apply,
            Submodule.Quotient.mk_add]
      map_smul' := by
        intro r X
        apply LinearMap.ext
        intro x
        induction x using Submodule.Quotient.induction_on with
        | H v =>
          simp only [map_smul, RingHom.id_apply, LinearMap.smul_apply, Submodule.mapQ_apply,
            Submodule.Quotient.mk_smul]
      map_lie' := by
        intro X Y
        apply LinearMap.ext
        intro x
        induction x using Submodule.Quotient.induction_on with
        | H v =>
          simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
            Submodule.mapQ_apply]
          rw [← Submodule.Quotient.mk_sub]
          have he : σ ⁅X, Y⁆ v = σ X (σ Y v) - σ Y (σ X v) := by
            simpa only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply] using
              LinearMap.congr_fun (σ.map_lie X Y) v
          simpa only [Submodule.mkQ_apply] using congrArg h.ker.mkQ he }
  have hρq (k : K) (v : V) :
      ρq k (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ k v) := rfl
  have hσq (X : L) (v : V) :
      σq X (Submodule.Quotient.mk v) = Submodule.Quotient.mk (σ X v) := rfl
  refine ⟨ρq, σq, q, hρq, hσq, hq, ⟨hqs, ?_, ?_⟩, hqpos, hqdef⟩
  · intro k x y
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      induction y using Submodule.Quotient.induction_on with
      | H w => simpa only [hρq, hq] using hK k v w
  · intro X x y
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      induction y using Submodule.Quotient.induction_on with
      | H w => simpa only [hσq, hq] using hL X v w


/-- The radical-quotient actions admit an invariant scalar-product core. -/
theorem exists_unitarizable_hermitian_radical_quotient
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hinv : IsInvariantHermitianForm ρ σ h)
    (hpos : ∀ v, 0 ≤ (h v v).re) :
    ∃ (ρq : Representation ℂ K (V ⧸ h.ker))
      (σq : L →ₗ⁅ℝ⁆ Module.End ℂ (V ⧸ h.ker)),
      (∀ k v, ρq k (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ k v)) ∧
      (∀ X v, σq X (Submodule.Quotient.mk v) = Submodule.Quotient.mk (σ X v)) ∧
      IsUnitarizable ρq σq := by
  obtain ⟨ρq, σq, q, hρq, hσq, hq, hqi, hqpos, hqdef⟩ :=
    exists_invariant_positive_definite_hermitian_radical_quotient ρ σ h hinv hpos
  let c : InnerProductSpace.Core ℂ (V ⧸ h.ker) :=
    { inner := fun x y ↦ q x y
      conj_inner_symm := fun x y ↦ hqi.1.eq y x
      re_inner_nonneg := hqpos
      add_left := fun x y z ↦ by simp
      smul_left := fun x y r ↦ by simp
      definite := fun x hx ↦ (hqdef x).mp hx }
  exact ⟨ρq, σq, hρq, hσq, c, hqi.2.1, hqi.2.2⟩

end Invariance

end Langlands.RealCoveringGroups
