import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactInducedMap
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # Finite generation descends to the inducing module -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω H K p l g V E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : Ω → LieCharacter ℂ l}
  {ρ : Representation ℂ K V} {η : Representation ℂ H E}
  {d : Ω → l →ₗ⁅ℂ⁆ End ℂ E} {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {r : IntertwiningMap (ρ.comp e.i) η}
  (h : IsCompactFamily P A.j A.r ν d σ r)

include h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
/-- Evaluation of a finite compact generating subspace generates the
inducing module, without any irreducibility condition on that module.

Blueprint: harish_chandra.finite_inducing
-/
theorem IsCompactFamily.finite_inducing (x : Ω) (hd : IsGKModule Q η (d x))
    (hg : IsFinitelyGeneratedLieAction (σ x)) : IsFinitelyGeneratedLieAction (d x) := by
  classical
  obtain ⟨S,hs,hg'⟩ := (lie_generation_iff _).mp hg
  let _ := hs.fintype
  choose B hb hB using fun v : S ↦ (h.compatible x).1.1 v.val
  let L := ⨆ v : S, (B v).toSubmodule
  have hf : Module.Finite ℂ L := by unfold L; infer_instance
  obtain ⟨F,hF,hf'⟩ := Submodule.fg_def.mp ((Module.Finite.iff_fg.mp hf).map r.toLinearMap)
  refine (lie_generation_iff _).mpr ⟨F,hF,fun U hu hu' ↦ ?_⟩
  have hl : L.map r.toLinearMap ≤ U := hf' ▸ Submodule.span_le.mpr hu
  let q := U.mkQ.comp r.toLinearMap
  have hq (v) : q v = 0 ↔ r v ∈ U := Submodule.Quotient.mk_eq_zero U
  let D : Submodule ℂ V := ⨅ k, LinearMap.ker (q.comp (ρ k))
  have hm (v) : v ∈ D ↔ ∀ k, q (ρ k v) = 0 := by
    simp only [D,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]
  have hk (k : K) (w : V) (hw : w ∈ D) : ρ k w ∈ D := by
    refine (hm _).mpr fun t ↦ ?_
    rw [← End.mul_apply,← map_mul]
    exact (hm w).mp hw _
  have hd' (Z : P.group.Lie) (v : V) (hv : v ∈ D) : q (σ x (P.embedding Z) v) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
    obtain ⟨a,ha,ht⟩ := (h.compatible x).2.2 Z v (f.comp q)
    have hz : a = 0 := P.group.separates fun k ↦ by
      rw [ha,LinearMap.comp_apply,(hm v).mp hv k,map_zero,map_zero]
    exact ht.symm.trans (hz ▸ map_zero _)
  have hp (Y : p) (v : V) (hv : q v = 0) : q (σ x (A.j Y) v) = 0 := by
    have hz := (hq _).mp hv
    rw [hq,h.parabolic]
    exact U.add_mem (hu' _ hz) (U.smul_mem _ hz)
  have htop : D = ⊤ := by
    apply hg'
    · intro v hv
      refine (hm _).mpr fun k ↦ (hq _).mpr (hl ⟨_,?_,rfl⟩)
      exact (le_iSup (fun w : S ↦ (B w).toSubmodule) ⟨v,hv⟩)
        ((B ⟨v,hv⟩).apply_mem_toSubmodule k (hb _))
    intro Y v hv
    refine (hm _).mpr fun k ↦ ?_
    obtain ⟨X,Z,he⟩ := A.sum (P.adjoint k Y)
    rw [(h.compatible x).2.1,he,map_add,LinearMap.add_apply,map_add,
      hp X _ ((hm _).mp hv k),hd' Z _ (hk k v hv),add_zero]
  refine top_unique fun w _ ↦ ?_
  obtain ⟨v,rfl⟩ := compact_induced_onto h x hd w
  have he := (hm v).mp (htop.symm ▸ Submodule.mem_top) 1
  rw [map_one,End.one_apply] at he
  exact (hq _).mp he

end Langlands.HarishChandra.Parabolic
