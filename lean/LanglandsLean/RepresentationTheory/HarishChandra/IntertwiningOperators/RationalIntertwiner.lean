import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteProjection
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompressedSchur
import LanglandsLean.RepresentationTheory.HarishChandra.Families.RationalCommutant

/-! # Rationality up to a scalar on admissible compact modules -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

variable {K V W Ω D : Type*} [Group K] [Monoid D] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {G : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} {η : Representation ℂ K W}

set_option maxHeartbeats 700000 in
/-- Rationality of the ratio to an arbitrary nonzero coefficient at a
simple parameter. No regularity assumption on the family T is made.

Blueprint: harish_chandra.rational_intertwiner
-/
theorem rational_intertwiner (hG : G.IsReductive) (h : G.IsRational ρ)
    (ha : G.FiniteMultiplicities ρ) (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (z₀ : Ω)
    (π : Ω → Representation ℂ D V) (σ : Ω → Representation ℂ D W) [(π z₀).IsIrreducible]
    (hπ : ∀ d x (a : Dual ℂ V), (fun z ↦ a (π z d x)) ∈ R)
    (hσ : ∀ d x (a : Dual ℂ W), (fun z ↦ a (σ z d x)) ∈ R)
    (e : ρ.Equiv η) (he : ∀ d x, e (π z₀ d x) = σ z₀ d (e x))
    (T : Ω → ρ.IntertwiningMap η) (ht : ∀ z ∈ S, ∀ d x, T z (π z d x) = σ z d (T z x))
    (u : V) (f : Dual ℂ W) (hf : f (e u) ≠ 0) (v : V) (g : Dual ℂ W) :
    ∃ p ∈ R, ∃ q ∈ R, p z₀ ≠ 0 ∧ ∀ z ∈ S, p z * g (T z v) = q z * f (T z u) := by
  obtain ⟨U, hU, hu, hv, r, hr, hc⟩ := finite_projection hG h ha u v
  let j := U.toSubmodule.subtype
  let k := e.toLinearMap.comp j
  let s := r.toLinearMap.comp e.symm.toLinearMap
  let A := fun z d ↦ r.toLinearMap.comp ((π z d).comp j)
  let B := fun z d ↦ s.comp ((σ z d).comp k)
  let X := fun z ↦ s.comp ((T z).toLinearMap.comp j)
  have hX (z : Ω) (x : U.toSubmodule) : k (X z x) = T z x.val := by
    have h' : e.symm (T z (r x.val).val) = (r (e.symm (T z x.val))).val :=
      hc (e.symm.toIntertwiningMap.comp (T z)) x.val
    change e (r (e.symm (T z x.val))).val = T z x.val
    rw [← h', hr, e.apply_symm_apply]
  have hA (d) (x) (a : Dual ℂ U.toSubmodule) : (fun z ↦ a (A z d x)) ∈ R :=
    hπ d (j x) (a.comp r.toLinearMap)
  have hB (d) (x) (a : Dual ℂ U.toSubmodule) : (fun z ↦ a (B z d x)) ∈ R :=
    hσ d (k x) (a.comp s)
  have he' (d : D) : B z₀ d = A z₀ d := by
    refine LinearMap.ext fun x ↦ ?_
    change r (e.symm (σ z₀ d (e x.val))) = r (π z₀ d x.val)
    rw [← he, e.symm_apply_apply]
  have ht' (z) (hz : z ∈ S) (d) (x : U.toSubmodule) :
      X z (A z d x) = B z d (X z x) := by
    change r (e.symm (T z (r (π z d x.val)).val)) = s (σ z d (k (X z x)))
    rw [hX, ← ht z hz]
    have ec : e.symm (T z (r (π z d x.val)).val) =
        (r (e.symm (T z (π z d x.val)))).val :=
      hc (e.symm.toIntertwiningMap.comp (T z)) (π z d x.val)
    rw [ec, hr]
    rfl
  obtain ⟨p, hp, q, hq, hp₀, hq'⟩ := rational_commutant R S z₀ A B hA hB he'
    (compressed_schur (π z₀) j r.toLinearMap hr) X ht' ⟨u, hu⟩ (f.comp k) hf ⟨v, hv⟩ (g.comp k)
  refine ⟨p, hp, q, hq, hp₀, fun z hz ↦ ?_⟩
  simpa only [LinearMap.comp_apply, hX] using hq' z hz

end Langlands.HarishChandra
