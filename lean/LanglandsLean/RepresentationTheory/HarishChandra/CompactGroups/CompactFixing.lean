import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactZeroDerivative

/-! # Pointwise stabilizers in the compact real form -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

variable {K J V : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  (h : G.IsRational ρ) (S : Set V)

include h

/-- Pointwise stabilizers of arbitrary sets of vectors are compact.

Blueprint: harish_chandra.compact_fixing
-/
theorem CompactRealForm.compact_fixing :
    ∃ C : Subgroup M.L, CompactSpace C ∧ ∀ k, k ∈ C ↔ ∀ v ∈ S, ρ (M.a k) v = v := by
  let C : Subgroup M.L :=
    { carrier := {k | ∀ v ∈ S, ρ (M.a k) v = v}
      one_mem' := fun v _ ↦ by rw [map_one M.a,map_one ρ,End.one_apply]
      mul_mem' := fun {a b} ha hb v hv ↦ by
        rw [map_mul M.a,map_mul ρ,End.mul_apply,hb v hv,ha v hv]
      inv_mem' := fun {a} ha v hv ↦ by
        calc
          ρ (M.a a⁻¹) v = ρ (M.a a⁻¹) (ρ (M.a a) v) := by rw [ha v hv]
          _ = v := by rw [← End.mul_apply,← map_mul,← map_mul,inv_mul_cancel,
            map_one M.a,map_one ρ,End.one_apply] }
  have he : (C : Set M.L) = ⋂ (v : S) (l : Dual ℂ V), {k | l (ρ (M.a k) v.val) = l v.val} := by
    ext k
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    refine ⟨fun hk v l ↦ congrArg l (hk v.val v.property),fun hk v hv ↦ ?_⟩
    apply sub_eq_zero.mp
    refine (forall_dual_apply_eq_zero_iff ℂ _).mp fun l ↦ ?_
    rw [map_sub,hk ⟨v,hv⟩ l,sub_self]
  refine ⟨C,isCompact_iff_compactSpace.mp ?_,fun _ ↦ Iff.rfl⟩
  apply IsClosed.isCompact
  rw [he]
  refine isClosed_iInter fun v ↦ isClosed_iInter fun l ↦ ?_
  obtain ⟨a,ha⟩ := h.2 v.val l
  apply isClosed_eq _ continuous_const
  exact (M.continuous a).congr fun k ↦ ha _

/-- The real infinitesimal stabilizer annihilates the entire vanishing ideal.

Blueprint: harish_chandra.compact_fixing
-/
theorem CompactRealForm.fixing_tangent {X : G.Lie} (hx : X ∈ Submodule.span ℝ (Set.range Z))
    {T : End ℂ V} (ht : G.HasDifferential ρ X T) (hz : ∀ v ∈ S, T v = 0)
    (a : G.Coord) (ha : ∀ k, (∀ v ∈ S, ρ (M.a k) v = v) → G.point (M.a k) a = 0) :
    G.tangent X a = 0 := by
  choose f hf using fun i : S × Dual ℂ V ↦ h.2 i.1.val i.2
  change ∀ i k, G.point k (f i) = i.2 (ρ k i.1.val) at hf
  let b (i : S × Dual ℂ V) := f i - algebraMap ℂ G.Coord (i.2 i.1.val)
  apply M.zero_derivative hx b _ _ a
  · intro k hk
    apply ha k
    intro v hv
    apply sub_eq_zero.mp
    refine (forall_dual_apply_eq_zero_iff ℂ _).mp fun l ↦ ?_
    have hh := hk (⟨v,hv⟩,l)
    rw [map_sub]
    simpa only [b,map_sub,hf,AlgHom.commutes,Algebra.algebraMap_self_apply] using hh
  · intro i
    simp only [b,map_sub,hf,map_one ρ,End.one_apply,AlgHom.commutes,
      Algebra.algebraMap_self_apply,sub_self]
  · intro i
    unfold b
    rw [map_sub,Orbit.invariant_coefficient ht i.1.val (hz _ i.1.property) _ _ (hf i),
      Derivation.map_algebraMap,sub_self]

end Langlands.HarishChandra.Jacquet
