import LanglandsLean.AlgebraicGroups.Forms.GaloisDescent
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Galois descent for vector spaces

The trace pairing proves that linearly independent fixed vectors
remain linearly independent after extension of scalars. Together with
the spanning theorem in `GaloisDescent.lean`, this gives bijectivity
of the canonical descent map.
-/

open scoped TensorProduct

namespace Langlands.Forms

universe u v

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

/-! ### The descent isomorphism

The independence argument uses the nondegenerate trace pairing of
the finite Galois extension. -/

section DescentStatements

variable {V : Type v} [AddCommGroup V] [Module E V]
variable [Module k V] [IsScalarTower k E V]
variable (ρ : (E ≃ₐ[k] E) → V ≃+ V)

/-- The fixed points of a semilinear action, as a `k`-submodule.
The `k`-scalar closure uses that the action is semilinear and that
`Gal(E/k)` fixes `k`. -/
def fixedSubmodule
    (hsemi : ∀ γ (c : E) v, ρ γ (c • v) = γ c • ρ γ v) :
    Submodule k V where
  carrier := {v | ∀ γ, ρ γ v = v}
  add_mem' hu hv γ := by rw [map_add, hu γ, hv γ]
  zero_mem' γ := map_zero _
  smul_mem' c v hv γ := by
    rw [← algebraMap_smul E c v, hsemi, AlgEquiv.commutes, hv γ]

/-- The canonical base-change map `E ⊗ₖ V^Γ → V`,
`c ⊗ v ↦ c • v`. -/
noncomputable def descentMap
    (hsemi : ∀ γ (c : E) v, ρ γ (c • v) = γ c • ρ γ v) :
    E ⊗[k] (fixedSubmodule (k := k) (E := E) ρ hsemi) →ₗ[E] V :=
  LinearMap.liftBaseChange E
    ((fixedSubmodule (k := k) (E := E) ρ hsemi).subtype)

/-- **Independence half of Galois descent**:
`k`-linearly independent fixed vectors remain `E`-linearly
independent. Unlike the spanning half, this uses that `E/k` is
Galois (via `E^Γ = k`).

Blueprint: forms.galois_descent_for_vector_spaces
-/
theorem linearIndependent_fixedPoints
    [IsGalois k E] [FiniteDimensional k E]
    (_hone : ∀ v, ρ 1 v = v)
    (_hmul : ∀ γ δ v, ρ (γ * δ) v = ρ γ (ρ δ v))
    (hsemi : ∀ γ (c : E) v, ρ γ (c • v) = γ c • ρ γ v)
    {ι : Type*} (v : ι → V) (hv : ∀ i γ, ρ γ (v i) = v i)
    (h : LinearIndependent k v) : LinearIndependent E v := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s a ha i hi
  have htrace (c : E) : ∑ j ∈ s, Algebra.trace k E (c * a j) • v j = 0 := by
    have hconj (γ : E ≃ₐ[k] E) : ∑ j ∈ s, γ (c * a j) • v j = 0 := by
      have hsum := congrArg (ρ γ) (congrArg (fun w : V ↦ c • w) ha)
      simpa only [Finset.smul_sum, smul_smul, map_sum, hsemi, hv,
        smul_zero, map_zero] using hsum
    calc
      ∑ j ∈ s, Algebra.trace k E (c * a j) • v j =
          ∑ j ∈ s, (∑ γ : E ≃ₐ[k] E, γ (c * a j)) • v j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← trace_eq_sum_automorphisms, algebraMap_smul]
      _ = ∑ γ : E ≃ₐ[k] E, ∑ j ∈ s, γ (c * a j) • v j := by
        simp_rw [Finset.sum_smul]
        exact Finset.sum_comm
      _ = 0 := by simp only [hconj, Finset.sum_const_zero]
  apply (traceForm_nondegenerate k E).2 (a i)
  intro c
  exact linearIndependent_iff'.mp h s (fun j ↦ Algebra.trace k E (c * a j))
    (htrace c) i hi

/-- **Galois descent for vector spaces, packaged**:
the base-change map from the fixed points is an
isomorphism — surjectivity is the spanning half
(`span_fixedPoints_eq_top`), injectivity the independence half.

Blueprint: forms.galois_descent_for_vector_spaces
-/
theorem descentMap_bijective
    [IsGalois k E] [FiniteDimensional k E]
    (hone : ∀ v, ρ 1 v = v)
    (hmul : ∀ γ δ v, ρ (γ * δ) v = ρ γ (ρ δ v))
    (hsemi : ∀ γ (c : E) v, ρ γ (c • v) = γ c • ρ γ v) :
    Function.Bijective (descentMap (k := k) (E := E) ρ hsemi) := by
  classical
  let W := fixedSubmodule (k := k) (E := E) ρ hsemi
  let b := Module.Free.chooseBasis k W
  let d := descentMap (k := k) (E := E) ρ hsemi
  have hb : LinearIndependent k (fun i ↦ (b i : V)) :=
    b.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hli : LinearIndependent E (fun i ↦ (b i : V)) :=
    linearIndependent_fixedPoints ρ hone hmul hsemi (fun i ↦ (b i : V))
      (fun i γ ↦ (b i).property γ) hb
  have hd : d ∘ b.baseChange E = fun i ↦ (b i : V) := by
    funext i
    simp only [Function.comp_apply, Module.Basis.baseChange_apply, d,
      descentMap, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, one_smul]
  constructor
  · apply LinearMap.injective_of_linearIndependent (b.baseChange E).span_eq
    rw [hd]
    exact hli
  · apply LinearMap.range_eq_top.mp
    apply le_antisymm le_top
    rw [← span_fixedPoints_eq_top ρ hone hmul hsemi]
    apply Submodule.span_le.mpr
    intro v hv
    refine ⟨(1 : E) ⊗ₜ[k] (⟨v, hv⟩ : W), ?_⟩
    change (1 : E) • v = v
    exact one_smul E v

end DescentStatements

/-- In a scalar extension with Galois action on the coefficients, the fixed
tensors are exactly the tensors of the form `1 ⊗ₜ v`. -/
theorem exists_one_tmul_eq_of_fixed [IsGalois k E] [FiniteDimensional k E]
    {V : Type v} [AddCommGroup V] [Module k V] (x : E ⊗[k] V)
    (hx : ∀ γ : E ≃ₐ[k] E,
      TensorProduct.map γ.toLinearMap (LinearMap.id : V →ₗ[k] V) x = x) :
    ∃ v : V, (1 : E) ⊗ₜ[k] v = x := by
  classical
  obtain ⟨t, ht⟩ := Algebra.trace_surjective k E 1
  let tr : E →ₗ[k] k :=
    (Algebra.trace k E).comp (LinearMap.mulLeft k t)
  let p : E ⊗[k] V →ₗ[k] V :=
    (TensorProduct.lid k V).toLinearMap.comp
      (TensorProduct.map tr (LinearMap.id : V →ₗ[k] V))
  have h (z : E ⊗[k] V) : (1 : E) ⊗ₜ[k] p z =
      ∑ γ : E ≃ₐ[k] E, γ t •
        TensorProduct.map γ.toLinearMap (LinearMap.id : V →ₗ[k] V) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul e v =>
      simp only [p, tr, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.mulLeft_apply]
      change (1 : E) ⊗ₜ[k] (Algebra.trace k E (t * e) • v) =
        ∑ γ : E ≃ₐ[k] E, γ t • (γ e ⊗ₜ[k] v)
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        trace_eq_sum_automorphisms, TensorProduct.sum_tmul]
      apply Finset.sum_congr rfl
      intro γ _
      rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y h₁ h₂ =>
      simp only [map_add, TensorProduct.tmul_add, smul_add, Finset.sum_add_distrib, h₁, h₂]
  refine ⟨p x, ?_⟩
  rw [h]
  simp_rw [hx]
  rw [← Finset.sum_smul, ← trace_eq_sum_automorphisms, ht, map_one, one_smul]

end Langlands.Forms
