import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.AlgebraicAverage

/-! # Infinitesimal invariance by taking the trace on the compact Lie algebra -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g p V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup p] [Module ℂ p]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)

include h in
/-- The Lie algebra of the compact group annihilates every fixed vector.

Blueprint: harish_chandra.trace_invariance
-/
theorem differential_fixed (v : V) (hv : v ∈ ρ.invariants) (Z : P.group.Lie) :
    σ (P.embedding Z) v = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  obtain ⟨a, ha, ht⟩ := h.2.2 Z v l
  have he : a = algebraMap ℂ P.group.Coord (l v) := P.group.separates fun k ↦ by
    rw [ha, hv k, AlgHom.commutes]; rfl
  rw [← ht, he]
  change Coalgebra.counit (R := ℂ) (Z.val (algebraMap ℂ P.group.Coord _)) = 0
  rw [Z.val.map_algebraMap, map_zero]

variable (j : p →ₗ[ℂ] g) (r : g →ₗ[ℂ] p) (s : g →ₗ[ℂ] P.group.Lie)
  (χ : p → ℂ) (q : Module.Dual ℂ V)
  (hs : ∀ X, X = j (r X) + P.embedding (s X))
  (hq : ∀ Y v, q (σ (j Y) v) = χ Y * q v)
  (ht : ∀ X, LinearMap.trace ℂ P.group.Lie
    (s.comp ((LieAlgebra.ad ℂ g X).comp P.embedding.toLinearMap)) = -χ (r X))

private theorem adjoint_pair (P : HarishChandraPair K g) :
    IsGKModule P P.adjoint (LieAlgebra.ad ℂ g) := ⟨P.rational, P.map_lie, P.differential⟩

include h hs hq ht

set_option maxHeartbeats 1000000 in
/-- The trace of the diagonal compact differentiation recovers parabolic
evaluation after the action map. This trace vanishes on fixed tensors.

Blueprint: harish_chandra.trace_invariance
-/
theorem trace_on_invariants (t : g ⊗[ℂ] V) (hi : t ∈ (P.adjoint.tprod ρ).invariants) :
    q (TensorProduct.lift σ.toLinearMap t) = 0 := by
  have := P.finite
  have : Module.Finite ℂ P.group.Lie :=
    Module.Finite.of_injective P.embedding.toLinearMap P.injective
  let C : g ⊗[ℂ] V →ₗ[ℂ] P.group.Lie :=
    TensorProduct.lift ((LinearMap.smulRightₗ q).comp s)
  let kAct := (diagonal (LieAlgebra.ad ℂ g) σ).toLinearMap.comp P.embedding.toLinearMap
  let D : g ⊗[ℂ] V →ₗ[ℂ] Module.End ℂ P.group.Lie :=
    (((LinearMap.llcomp ℂ _ _ _) C).comp kAct).flip
  have he (X : g) (v : V) :
      D (X ⊗ₜ[ℂ] v) =
        (q.comp ((σ.toLinearMap.comp P.embedding.toLinearMap).flip v)).smulRight (s X)
          - q v • (s.comp ((LieAlgebra.ad ℂ g X).comp P.embedding.toLinearMap)) := by
    refine LinearMap.ext fun Z ↦ ?_
    change C (diagonal (LieAlgebra.ad ℂ g) σ (P.embedding Z) (X ⊗ₜ[ℂ] v)) = _
    rw [diagonal_tmul, map_add]
    change q v • s ⁅P.embedding Z, X⁆ + q (σ (P.embedding Z) v) • s X =
      q (σ (P.embedding Z) v) • s X - q v • s ⁅X, P.embedding Z⁆
    rw [← lie_skew, map_neg, smul_neg, add_comm, sub_eq_add_neg]
  have tr (u : g ⊗[ℂ] V) :
      LinearMap.trace ℂ P.group.Lie (D u) = q (TensorProduct.lift σ.toLinearMap u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul X v =>
      rw [he, map_sub, LinearMap.trace_smulRight, map_smul, ht]
      change q (σ (P.embedding (s X)) v) - q v * -χ (r X) = q (σ X v)
      conv_rhs => rw [hs X, map_add, LinearMap.add_apply, map_add, hq]
      rw [mul_neg, sub_neg_eq_add, mul_comm, add_comm]
  have hz : D t = 0 := by
    refine LinearMap.ext fun Z ↦ ?_
    change C (diagonal (LieAlgebra.ad ℂ g) σ (P.embedding Z) t) = 0
    rw [differential_fixed (tensor (adjoint_pair P) h) t hi Z, map_zero]
  rw [← tr, hz, map_zero]

/-- The invariant average of parabolic evaluation kills the full Lie
algebra action under the trace relation.

Blueprint: harish_chandra.trace_invariance
-/
theorem average_invariant (L : Module.Dual ℂ V)
    (hL : ∀ k v, L (ρ k v) = L v) (he : ∀ v ∈ ρ.invariants, L v = q v)
    (X : g) (v : V) : L (σ X v) = 0 := by
  let A := TensorProduct.lift σ.toLinearMap
  have hA (k : K) (t : g ⊗[ℂ] V) : A ((P.adjoint.tprod ρ) k t) = ρ k (A t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul Y w => exact (h.2.1 k Y w).symm
  have hT := tensor (adjoint_pair P) h
  refine vanish_on_invariants (hT.1.semisimple P.reductive) (L.comp A) ?_ ?_ (X ⊗ₜ[ℂ] v)
  · intro k t
    rw [LinearMap.comp_apply, hA, hL, LinearMap.comp_apply]
  · intro t hit
    have hv : A t ∈ ρ.invariants := fun k ↦ by rw [← hA, hit k]
    rw [LinearMap.comp_apply, he _ hv]
    exact trace_on_invariants h j r s χ q hs hq ht t hit

end Langlands.HarishChandra
