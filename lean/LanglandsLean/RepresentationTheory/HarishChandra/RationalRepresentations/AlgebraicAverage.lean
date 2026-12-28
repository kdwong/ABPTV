import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Invariants

/-! # Invariant averages and the trace pairing over a reductive group -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V E : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K E}

/-- An invariant functional on a semisimple representation is determined
by the restriction to the fixed vectors.

Blueprint: harish_chandra.algebraic_average
-/
theorem vanish_on_invariants (hs : ρ.IsSemisimpleRepresentation) (l : Module.Dual ℂ V)
    (hi : ∀ k v, l (ρ k v) = l v) (hz : ∀ v ∈ ρ.invariants, l v = 0) (v : V) :
    l v = 0 := by
  by_contra hv
  let q : ρ.IntertwiningMap (trivial ℂ K ℂ) := ⟨l, fun k ↦ LinearMap.ext (hi k)⟩
  have hq : Function.Surjective q := by
    intro z
    exact ⟨(z / l v) • v, by
      change l ((z / l v) • v) = z
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  obtain ⟨a, ha⟩ := exists_intertwining_lift_of_semisimple hs q hq (IntertwiningMap.id _)
  have hinv : a 1 ∈ ρ.invariants := fun k ↦ (a.isIntertwining _ _ k 1).symm
  exact one_ne_zero ((show l (a 1) = 1 from ha 1).symm.trans (hz _ hinv))

/-- The invariant average of any functional, constructed by splitting off
the trivial isotypic component.

Blueprint: harish_chandra.algebraic_average
-/
theorem existsUnique_average (hs : ρ.IsSemisimpleRepresentation) (q : Module.Dual ℂ V) :
    ∃! l : Module.Dual ℂ V, (∀ k v, l (ρ k v) = l v) ∧ (∀ v ∈ ρ.invariants, l v = q v) := by
  let S : Subrepresentation ρ :=
    ⟨ρ.invariants, fun k v hv ↦ (show ρ k v = v from hv k).symm ▸ hv⟩
  obtain ⟨p, hp⟩ := equivariant_retraction hs S
  let l := q.comp (S.toSubmodule.subtype.comp p.toLinearMap)
  have hi (k : K) (v : V) : l (ρ k v) = l v := by
    change q (p (ρ k v)).val = q (p v).val
    rw [p.isIntertwining]
    exact congrArg q ((show (p v).val ∈ ρ.invariants from (p v).property) k)
  have he (v : V) (hv : v ∈ ρ.invariants) : l v = q v :=
    congrArg q (congrArg Subtype.val (hp ⟨v, hv⟩))
  refine ⟨l, ⟨hi, he⟩, ?_⟩
  rintro l' ⟨hi', he'⟩
  refine LinearMap.ext fun v ↦ sub_eq_zero.mp (vanish_on_invariants hs (l' - l) ?_ ?_ v)
  · intro k x
    simp only [LinearMap.sub_apply, hi, hi']
  · intro x hx
    simp only [LinearMap.sub_apply, he x hx, he' x hx, sub_self]

/-- The trace pairing detects each nonzero equivariant map with finite
source when both representations are semisimple.

Blueprint: harish_chandra.algebraic_average
-/
theorem nonzero_trace_comp [Module.Finite ℂ V] (hs : ρ.IsSemisimpleRepresentation)
    (ht : τ.IsSemisimpleRepresentation) (a : ρ.IntertwiningMap τ) (ha : a ≠ 0) :
    ∃ b : τ.IntertwiningMap ρ, LinearMap.trace ℂ V (b.toLinearMap.comp a.toLinearMap) ≠ 0 := by
  let S := a.range _ _
  let q : ρ.IntertwiningMap S.toRepresentation :=
    ⟨a.toLinearMap.rangeRestrict, fun k ↦ LinearMap.ext fun v ↦
      Subtype.ext (a.isIntertwining _ _ k v)⟩
  obtain ⟨p, hp⟩ := equivariant_retraction ht S
  obtain ⟨s, hs'⟩ := exists_intertwining_lift_of_semisimple hs q
    a.toLinearMap.surjective_rangeRestrict (IntertwiningMap.id _)
  let b := s.comp p
  have he (v : V) : a (b (a v)) = a v := by
    have hv : p (a v) = q v := hp (q v)
    change a (s (p (a v))) = a v
    rw [hv]
    exact congrArg Subtype.val (hs' (q v))
  have hid : IsIdempotentElem (b.toLinearMap.comp a.toLinearMap) :=
    LinearMap.ext fun v ↦ congrArg b (he v)
  refine ⟨b, fun hz ↦ ha ?_⟩
  have hb := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hid).mp hz
  exact DFunLike.ext _ _ fun v ↦ (he v).symm.trans
    ((congrArg a (LinearMap.congr_fun hb v)).trans (map_zero a))

end Langlands.HarishChandra
