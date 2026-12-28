import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Analysis.Complex.Basic

/-! # Evaluation of a pairing on the identity tensor -/

noncomputable section

open Representation
open scoped TensorProduct

namespace Langlands.HarishChandra

variable {K V W U : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {π : Representation ℂ K U}

/-- Compute the pairing on the invariant tensor corresponding to the
identity endomorphism of a finite-dimensional compact representation.

Blueprint: harish_chandra.trace_pairing
-/
theorem trace_on_identity [Module.Finite ℂ U] (a : π.IntertwiningMap ρ)
    (b : π.dual.IntertwiningMap τ) (Q : Module.Dual ℂ (W ⊗[ℂ] V)) (C : Module.End ℂ U)
    (he : ∀ f u, Q (b f ⊗ₜ[ℂ] a u) = f (C u)) :
    ∃ t : Module.Dual ℂ U ⊗[ℂ] U, b.tensor a t ∈ (τ.tprod ρ).invariants ∧
      Q (b.tensor a t) = LinearMap.trace ℂ U C := by
  let e := Representation.Equiv.dualTensorHom π π
  let t := e.symm LinearMap.id
  have ht : t ∈ (π.dual.tprod π).invariants := by
    intro k
    apply e.injective
    change e.toIntertwiningMap ((π.dual.tprod π) k t) = e t
    rw [e.toIntertwiningMap.isIntertwining]
    change (π.linHom π) k (e t) = e t
    have he' : e t = LinearMap.id := e.apply_symm_apply _
    rw [he']
    exact LinearMap.ext fun v ↦ by simp
  refine ⟨t, fun k ↦ ?_, ?_⟩
  · rw [← (b.tensor a).isIntertwining, ht k]
  have h (x : Module.Dual ℂ U ⊗[ℂ] U) :
      Q (b.tensor a x) = LinearMap.trace ℂ U ((e x).comp C) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.add_comp, map_add]
    | tmul f u =>
      change Q (b f ⊗ₜ[ℂ] a u) = LinearMap.trace ℂ U ((f.comp C).smulRight u)
      rw [he, LinearMap.trace_smulRight]
      rfl
  rw [h, show e t = LinearMap.id from e.apply_symm_apply _, LinearMap.id_comp]

/-- Interchange of factors carries the average of the pairing to the
average of the interchanged pairing.

Blueprint: harish_chandra.trace_pairing
-/
theorem average_flip (q l : Module.Dual ℂ (W ⊗[ℂ] V))
    (hi : ∀ k t, l ((τ.tprod ρ) k t) = l t)
    (he : ∀ t ∈ (τ.tprod ρ).invariants, l t = q t) :
    let s := (TensorProduct.comm ℂ V W).toLinearMap
    (∀ k t, l (s ((ρ.tprod τ) k t)) = l (s t)) ∧
      ∀ t ∈ (ρ.tprod τ).invariants, l (s t) = q (s t) := by
  let a := (Representation.TensorProduct.comm ρ τ).toIntertwiningMap
  constructor
  · intro k t
    change l (a ((ρ.tprod τ) k t)) = l (a t)
    rw [a.isIntertwining, hi]
  · intro t ht
    exact he (a t) (fun k ↦ by rw [← a.isIntertwining, ht k])

end Langlands.HarishChandra
